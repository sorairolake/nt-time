// SPDX-FileCopyrightText: 2023 Shun Sakai
//
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Implementations of conversions between [`FileTime`] and [Unix time].
//!
//! [Unix time]: https://en.wikipedia.org/wiki/Unix_time

use core::time::Duration;

use super::{FILE_TIMES_PER_SEC, FileTime};
use crate::error::{FileTimeRangeError, FileTimeRangeErrorKind};

// TODO: use `u64::strict_cast_signed()` when stable.
//
// - <https://github.com/rust-lang/rust/issues/154650>
const UNIX_EPOCH_AS_FILE_TIME_SECS: i64 =
    FileTime::UNIX_EPOCH.to_duration().as_secs().cast_signed();
// TODO: use `u64::strict_cast_signed()` when stable.
//
// - <https://github.com/rust-lang/rust/issues/154650>
const UNIX_EPOCH_AS_FILE_TIME_NANOS: i128 =
    FileTime::UNIX_EPOCH.to_duration().as_nanos().cast_signed();

impl FileTime {
    /// Creates a `FileTime` with the given [Unix time] in seconds and
    /// additional nanoseconds.
    ///
    /// If `nanos` is greater than 1 billion (the number of nanoseconds in a
    /// second), then it will carry over into the seconds provided.
    ///
    /// # Errors
    ///
    /// Returns [`Err`] if the provided Unix time is out of range for the file
    /// time.
    ///
    /// # Examples
    ///
    /// ```
    /// use core::time::Duration;
    ///
    /// use nt_time::FileTime;
    ///
    /// assert_eq!(
    ///     FileTime::from_unix_time(-11_644_473_600, 0),
    ///     Ok(FileTime::NT_TIME_EPOCH)
    /// );
    /// assert_eq!(FileTime::from_unix_time(0, 0), Ok(FileTime::UNIX_EPOCH));
    /// assert_eq!(
    ///     FileTime::from_unix_time(910_692_730_085, 477_580_700),
    ///     Ok(FileTime::SIGNED_MAX)
    /// );
    /// assert_eq!(
    ///     FileTime::from_unix_time(1_833_029_933_770, 955_161_500),
    ///     Ok(FileTime::MAX)
    /// );
    ///
    /// // The number of nanoseconds is greater than 1 billion.
    /// assert_eq!(
    ///     FileTime::from_unix_time(0, 1_000_000_000),
    ///     FileTime::from_unix_time(1, 0)
    /// );
    ///
    /// // Before `1601-01-01 00:00:00 UTC`.
    /// assert!(FileTime::from_unix_time(-11_644_473_601, 999_999_999).is_err());
    /// // After `+60056-05-28 05:36:10.955161500 UTC`.
    /// assert!(FileTime::from_unix_time(1_833_029_933_770, 955_161_600).is_err());
    /// ```
    ///
    /// [Unix time]: https://en.wikipedia.org/wiki/Unix_time
    pub fn from_unix_time(secs: i64, nanos: u32) -> Result<Self, FileTimeRangeError> {
        let ft = Self::from_unix_time_secs(secs)?
            .checked_add(Duration::from_nanos(nanos.into()))
            .ok_or(FileTimeRangeErrorKind::Overflow)?;
        Ok(ft)
    }

    /// Creates a `FileTime` with the given [Unix time] in seconds.
    ///
    /// # Errors
    ///
    /// Returns [`Err`] if `secs` is out of range for the file time.
    ///
    /// # Examples
    ///
    /// ```
    /// use core::time::Duration;
    ///
    /// use nt_time::FileTime;
    ///
    /// assert_eq!(
    ///     FileTime::from_unix_time_secs(-11_644_473_600),
    ///     Ok(FileTime::NT_TIME_EPOCH)
    /// );
    /// assert_eq!(FileTime::from_unix_time_secs(0), Ok(FileTime::UNIX_EPOCH));
    /// assert_eq!(
    ///     FileTime::from_unix_time_secs(910_692_730_085),
    ///     Ok(FileTime::SIGNED_MAX - Duration::from_nanos(477_580_700))
    /// );
    /// assert_eq!(
    ///     FileTime::from_unix_time_secs(1_833_029_933_770),
    ///     Ok(FileTime::MAX - Duration::from_nanos(955_161_500))
    /// );
    ///
    /// // Before `1601-01-01 00:00:00 UTC`.
    /// assert!(FileTime::from_unix_time_secs(-11_644_473_601).is_err());
    /// // After `+60056-05-28 05:36:10.955161500 UTC`.
    /// assert!(FileTime::from_unix_time_secs(1_833_029_933_771).is_err());
    /// ```
    ///
    /// [Unix time]: https://en.wikipedia.org/wiki/Unix_time
    pub fn from_unix_time_secs(secs: i64) -> Result<Self, FileTimeRangeError> {
        let duration = secs
            .checked_add(UNIX_EPOCH_AS_FILE_TIME_SECS)
            .ok_or(FileTimeRangeErrorKind::Overflow)?;
        let ft = u64::try_from(duration)
            .map_err(|_| FileTimeRangeErrorKind::Negative)?
            .checked_mul(FILE_TIMES_PER_SEC)
            .ok_or(FileTimeRangeErrorKind::Overflow)?;
        Ok(Self::new(ft))
    }

    /// Creates a `FileTime` with the given [Unix time] in milliseconds.
    ///
    /// # Errors
    ///
    /// Returns [`Err`] if `millis` is out of range for the file time.
    ///
    /// # Examples
    ///
    /// ```
    /// use core::time::Duration;
    ///
    /// use nt_time::FileTime;
    ///
    /// assert_eq!(
    ///     FileTime::from_unix_time_millis(-11_644_473_600_000),
    ///     Ok(FileTime::NT_TIME_EPOCH)
    /// );
    /// assert_eq!(FileTime::from_unix_time_millis(0), Ok(FileTime::UNIX_EPOCH));
    /// assert_eq!(
    ///     FileTime::from_unix_time_millis(910_692_730_085_477),
    ///     Ok(FileTime::SIGNED_MAX - Duration::from_nanos(580_700))
    /// );
    /// assert_eq!(
    ///     FileTime::from_unix_time_millis(1_833_029_933_770_955),
    ///     Ok(FileTime::MAX - Duration::from_nanos(161_500))
    /// );
    ///
    /// // Before `1601-01-01 00:00:00 UTC`.
    /// assert!(FileTime::from_unix_time_millis(-11_644_473_600_001).is_err());
    /// // After `+60056-05-28 05:36:10.955161500 UTC`.
    /// assert!(FileTime::from_unix_time_millis(1_833_029_933_770_956).is_err());
    /// ```
    ///
    /// [Unix time]: https://en.wikipedia.org/wiki/Unix_time
    pub fn from_unix_time_millis(millis: i64) -> Result<Self, FileTimeRangeError> {
        // TODO: use `i64::widen()` when stable.
        //
        // - <https://github.com/rust-lang/rust/issues/154330>
        let nanos = i128::from(millis) * 1_000_000;
        Self::from_unix_time_nanos(nanos)
    }

    /// Creates a `FileTime` with the given [Unix time] in microseconds.
    ///
    /// # Errors
    ///
    /// Returns [`Err`] if `micros` is out of range for the file time.
    ///
    /// # Examples
    ///
    /// ```
    /// use core::time::Duration;
    ///
    /// use nt_time::FileTime;
    ///
    /// assert_eq!(
    ///     FileTime::from_unix_time_micros(-11_644_473_600_000_000),
    ///     Ok(FileTime::NT_TIME_EPOCH)
    /// );
    /// assert_eq!(FileTime::from_unix_time_micros(0), Ok(FileTime::UNIX_EPOCH));
    /// assert_eq!(
    ///     FileTime::from_unix_time_micros(910_692_730_085_477_580),
    ///     Ok(FileTime::SIGNED_MAX - Duration::from_nanos(700))
    /// );
    /// assert_eq!(
    ///     FileTime::from_unix_time_micros(1_833_029_933_770_955_161),
    ///     Ok(FileTime::MAX - Duration::from_nanos(500))
    /// );
    ///
    /// // Before `1601-01-01 00:00:00 UTC`.
    /// assert!(FileTime::from_unix_time_micros(-11_644_473_600_000_001).is_err());
    /// // After `+60056-05-28 05:36:10.955161500 UTC`.
    /// assert!(FileTime::from_unix_time_micros(1_833_029_933_770_955_162).is_err());
    /// ```
    ///
    /// [Unix time]: https://en.wikipedia.org/wiki/Unix_time
    pub fn from_unix_time_micros(micros: i64) -> Result<Self, FileTimeRangeError> {
        // TODO: use `i64::widen()` when stable.
        //
        // - <https://github.com/rust-lang/rust/issues/154330>
        let nanos = i128::from(micros) * 1000;
        Self::from_unix_time_nanos(nanos)
    }

    /// Creates a `FileTime` with the given [Unix time] in nanoseconds.
    ///
    /// # Errors
    ///
    /// Returns [`Err`] if `nanos` is out of range for the file time.
    ///
    /// # Examples
    ///
    /// ```
    /// use nt_time::FileTime;
    ///
    /// assert_eq!(
    ///     FileTime::from_unix_time_nanos(-11_644_473_600_000_000_000),
    ///     Ok(FileTime::NT_TIME_EPOCH)
    /// );
    /// assert_eq!(FileTime::from_unix_time_nanos(0), Ok(FileTime::UNIX_EPOCH));
    /// assert_eq!(
    ///     FileTime::from_unix_time_nanos(910_692_730_085_477_580_700),
    ///     Ok(FileTime::SIGNED_MAX)
    /// );
    /// assert_eq!(
    ///     FileTime::from_unix_time_nanos(1_833_029_933_770_955_161_500),
    ///     Ok(FileTime::MAX)
    /// );
    ///
    /// // Before `1601-01-01 00:00:00 UTC`.
    /// assert!(FileTime::from_unix_time_nanos(-11_644_473_600_000_000_001).is_err());
    /// // After `+60056-05-28 05:36:10.955161500 UTC`.
    /// assert!(FileTime::from_unix_time_nanos(1_833_029_933_770_955_161_600).is_err());
    /// ```
    ///
    /// [Unix time]: https://en.wikipedia.org/wiki/Unix_time
    pub fn from_unix_time_nanos(nanos: i128) -> Result<Self, FileTimeRangeError> {
        let duration = nanos
            .checked_add(UNIX_EPOCH_AS_FILE_TIME_NANOS)
            .ok_or(FileTimeRangeErrorKind::Overflow)?;
        let ft = u64::try_from(duration.div_euclid(100)).map_err(|_| {
            if duration.is_negative() {
                FileTimeRangeErrorKind::Negative
            } else {
                FileTimeRangeErrorKind::Overflow
            }
        })?;
        Ok(Self::new(ft))
    }

    #[expect(clippy::cast_possible_truncation)]
    /// Returns [Unix time] in seconds and additional nanoseconds representing
    /// the same date and time as this `FileTime`.
    ///
    /// # Examples
    ///
    /// ```
    /// use nt_time::FileTime;
    ///
    /// assert_eq!(FileTime::NT_TIME_EPOCH.to_unix_time(), (-11_644_473_600, 0));
    /// assert_eq!(FileTime::UNIX_EPOCH.to_unix_time(), (0, 0));
    /// assert_eq!(
    ///     FileTime::SIGNED_MAX.to_unix_time(),
    ///     (910_692_730_085, 477_580_700)
    /// );
    /// assert_eq!(
    ///     FileTime::MAX.to_unix_time(),
    ///     (1_833_029_933_770, 955_161_500)
    /// );
    /// ```
    ///
    /// [Unix time]: https://en.wikipedia.org/wiki/Unix_time
    #[must_use]
    pub const fn to_unix_time(self) -> (i64, u32) {
        let (secs, subsec_nanos) = (
            self.to_unix_time_secs(),
            // TODO: use `u64::truncate()` when stable.
            //
            // - <https://github.com/rust-lang/rust/issues/154330>
            ((self.to_raw() % FILE_TIMES_PER_SEC) * 100) as u32,
        );
        (secs, subsec_nanos)
    }

    /// Returns [Unix time] in seconds representing the same date and time as
    /// this `FileTime`.
    ///
    /// # Examples
    ///
    /// ```
    /// use nt_time::FileTime;
    ///
    /// assert_eq!(FileTime::NT_TIME_EPOCH.to_unix_time_secs(), -11_644_473_600);
    /// assert_eq!(FileTime::UNIX_EPOCH.to_unix_time_secs(), 0);
    /// assert_eq!(FileTime::SIGNED_MAX.to_unix_time_secs(), 910_692_730_085);
    /// assert_eq!(FileTime::MAX.to_unix_time_secs(), 1_833_029_933_770);
    /// ```
    ///
    /// [Unix time]: https://en.wikipedia.org/wiki/Unix_time
    #[must_use]
    pub const fn to_unix_time_secs(self) -> i64 {
        // TODO: use `u64::strict_cast_signed()` when stable.
        //
        // - <https://github.com/rust-lang/rust/issues/154650>
        (self.to_raw() / FILE_TIMES_PER_SEC).cast_signed() - UNIX_EPOCH_AS_FILE_TIME_SECS
    }

    #[expect(clippy::cast_possible_truncation)]
    /// Returns [Unix time] in milliseconds which represents the same date and
    /// time as this `FileTime`.
    ///
    /// # Examples
    ///
    /// ```
    /// use nt_time::FileTime;
    ///
    /// assert_eq!(
    ///     FileTime::NT_TIME_EPOCH.to_unix_time_millis(),
    ///     -11_644_473_600_000
    /// );
    /// assert_eq!(FileTime::UNIX_EPOCH.to_unix_time_millis(), 0);
    /// assert_eq!(
    ///     FileTime::SIGNED_MAX.to_unix_time_millis(),
    ///     910_692_730_085_477
    /// );
    /// assert_eq!(FileTime::MAX.to_unix_time_millis(), 1_833_029_933_770_955);
    /// ```
    ///
    /// [Unix time]: https://en.wikipedia.org/wiki/Unix_time
    #[must_use]
    pub const fn to_unix_time_millis(self) -> i64 {
        // TODO: use `i128::truncate()` when stable.
        //
        // - <https://github.com/rust-lang/rust/issues/154330>
        self.to_unix_time_nanos().div_euclid(1_000_000) as i64
    }

    #[expect(clippy::cast_possible_truncation)]
    /// Returns [Unix time] in microseconds representing the same date and time
    /// as this `FileTime`.
    ///
    /// # Examples
    ///
    /// ```
    /// use nt_time::FileTime;
    ///
    /// assert_eq!(
    ///     FileTime::NT_TIME_EPOCH.to_unix_time_micros(),
    ///     -11_644_473_600_000_000
    /// );
    /// assert_eq!(FileTime::UNIX_EPOCH.to_unix_time_micros(), 0);
    /// assert_eq!(
    ///     FileTime::SIGNED_MAX.to_unix_time_micros(),
    ///     910_692_730_085_477_580
    /// );
    /// assert_eq!(
    ///     FileTime::MAX.to_unix_time_micros(),
    ///     1_833_029_933_770_955_161
    /// );
    /// ```
    ///
    /// [Unix time]: https://en.wikipedia.org/wiki/Unix_time
    #[must_use]
    pub const fn to_unix_time_micros(self) -> i64 {
        // TODO: use `i128::truncate()` when stable.
        //
        // - <https://github.com/rust-lang/rust/issues/154330>
        self.to_unix_time_nanos().div_euclid(1000) as i64
    }

    /// Returns [Unix time] in nanoseconds representing the same date and time
    /// as this `FileTime`.
    ///
    /// # Examples
    ///
    /// ```
    /// use nt_time::FileTime;
    ///
    /// assert_eq!(
    ///     FileTime::NT_TIME_EPOCH.to_unix_time_nanos(),
    ///     -11_644_473_600_000_000_000
    /// );
    /// assert_eq!(FileTime::UNIX_EPOCH.to_unix_time_nanos(), 0);
    /// assert_eq!(
    ///     FileTime::SIGNED_MAX.to_unix_time_nanos(),
    ///     910_692_730_085_477_580_700
    /// );
    /// assert_eq!(
    ///     FileTime::MAX.to_unix_time_nanos(),
    ///     1_833_029_933_770_955_161_500
    /// );
    /// ```
    ///
    /// [Unix time]: https://en.wikipedia.org/wiki/Unix_time
    #[must_use]
    pub const fn to_unix_time_nanos(self) -> i128 {
        // TODO: use `u64::widen()` and `u128::strict_cast_signed()` when
        // stable.
        //
        // - <https://github.com/rust-lang/rust/issues/154330>
        // - <https://github.com/rust-lang/rust/issues/154650>
        (self.to_raw() as i128 * 100) - UNIX_EPOCH_AS_FILE_TIME_NANOS
    }
}

#[cfg(test)]
mod tests {
    #[cfg(feature = "std")]
    use proptest::{prop_assert, prop_assert_eq, prop_assume};
    #[cfg(feature = "std")]
    use test_strategy::proptest;

    use super::*;

    const NANOS_PER_SEC: u32 = 1_000_000_000;

    #[test]
    fn from_unix_time_before_nt_time_epoch() {
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_601, u32::MAX).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_601, NANOS_PER_SEC).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_601, NANOS_PER_SEC - 1).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_601, NANOS_PER_SEC - 99).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_601, NANOS_PER_SEC - 100).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_601, u32::MIN).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time(i64::MIN, u32::MAX).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time(i64::MIN, NANOS_PER_SEC).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time(i64::MIN, NANOS_PER_SEC - 1).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time(i64::MIN, u32::MIN).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_before_nt_time_epoch_roundtrip(
        #[strategy(..=-11_644_473_601_i64)] secs: i64,
        nanos: u32,
    ) {
        prop_assert_eq!(
            FileTime::from_unix_time(secs, nanos).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
    }

    #[test]
    fn from_unix_time() {
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_600, 0).unwrap(),
            FileTime::NT_TIME_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_600, 1).unwrap(),
            FileTime::NT_TIME_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_600, 99).unwrap(),
            FileTime::NT_TIME_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_600, 100).unwrap(),
            FileTime::new(1)
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_600, NANOS_PER_SEC - 100).unwrap(),
            FileTime::new(FILE_TIMES_PER_SEC - 1)
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_600, NANOS_PER_SEC - 99).unwrap(),
            FileTime::new(FILE_TIMES_PER_SEC - 1)
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_600, NANOS_PER_SEC - 1).unwrap(),
            FileTime::new(FILE_TIMES_PER_SEC - 1)
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_600, NANOS_PER_SEC).unwrap(),
            FileTime::new(FILE_TIMES_PER_SEC)
        );
        assert_eq!(
            FileTime::from_unix_time(-11_644_473_599, 0).unwrap(),
            FileTime::new(FILE_TIMES_PER_SEC)
        );
        assert_eq!(
            FileTime::from_unix_time(i64::default() - 1, NANOS_PER_SEC - 100).unwrap(),
            FileTime::UNIX_EPOCH - Duration::from_nanos(100)
        );
        assert_eq!(
            FileTime::from_unix_time(i64::default() - 1, NANOS_PER_SEC - 99).unwrap(),
            FileTime::UNIX_EPOCH - Duration::from_nanos(100)
        );
        assert_eq!(
            FileTime::from_unix_time(i64::default() - 1, NANOS_PER_SEC - 1).unwrap(),
            FileTime::UNIX_EPOCH - Duration::from_nanos(100)
        );
        assert_eq!(
            FileTime::from_unix_time(i64::default() - 1, NANOS_PER_SEC).unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time(i64::default(), u32::MIN).unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time(i64::default(), 1).unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time(i64::default(), 99).unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time(i64::default(), 100).unwrap(),
            FileTime::UNIX_EPOCH + Duration::from_nanos(100)
        );
        assert_eq!(
            FileTime::from_unix_time(910_692_730_085, 477_580_700).unwrap(),
            FileTime::SIGNED_MAX
        );
        assert_eq!(
            FileTime::from_unix_time(1_833_029_933_770, 955_161_500).unwrap(),
            FileTime::MAX
        );
        assert_eq!(
            FileTime::from_unix_time(1_833_029_933_770, 955_161_501).unwrap(),
            FileTime::MAX
        );
        assert_eq!(
            FileTime::from_unix_time(1_833_029_933_770, 955_161_599).unwrap(),
            FileTime::MAX
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_roundtrip(
        #[strategy(-11_644_473_600..=1_833_029_933_770_i64)] secs: i64,
        #[strategy(..NANOS_PER_SEC)] nanos: u32,
    ) {
        if secs == 1_833_029_933_770 {
            prop_assume!(nanos < 955_161_600);
        }

        prop_assert!(FileTime::from_unix_time(secs, nanos).is_ok());
    }

    #[test]
    fn from_unix_time_with_too_big_date_time() {
        assert_eq!(
            FileTime::from_unix_time(1_833_029_933_770, 955_161_600).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time(1_833_029_933_770, NANOS_PER_SEC - 1).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time(1_833_029_933_770, NANOS_PER_SEC).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time(1_833_029_933_770, u32::MAX).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time(i64::MAX, u32::MIN).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time(i64::MAX, NANOS_PER_SEC - 1).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time(i64::MAX, NANOS_PER_SEC).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time(i64::MAX, u32::MAX).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_with_too_big_date_time_roundtrip(
        #[strategy(1_833_029_933_770_i64..)] secs: i64,
        #[strategy(..NANOS_PER_SEC)] nanos: u32,
    ) {
        if secs == 1_833_029_933_770 {
            prop_assume!(nanos >= 955_161_600);
        }

        prop_assert_eq!(
            FileTime::from_unix_time(secs, nanos).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
    }

    #[test]
    fn from_unix_time_secs_before_nt_time_epoch() {
        assert_eq!(
            FileTime::from_unix_time_secs(-11_644_473_601).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time_secs(i64::MIN).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_secs_before_nt_time_epoch_roundtrip(
        #[strategy(..=-11_644_473_601_i64)] ts: i64,
    ) {
        prop_assert_eq!(
            FileTime::from_unix_time_secs(ts).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
    }

    #[test]
    fn from_unix_time_secs() {
        assert_eq!(
            FileTime::from_unix_time_secs(-11_644_473_600).unwrap(),
            FileTime::NT_TIME_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_secs(-11_644_473_599).unwrap(),
            FileTime::new(FILE_TIMES_PER_SEC)
        );
        assert_eq!(
            FileTime::from_unix_time_secs(i64::default() - 1).unwrap(),
            FileTime::UNIX_EPOCH - Duration::from_secs(1)
        );
        assert_eq!(
            FileTime::from_unix_time_secs(i64::default()).unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_secs(i64::default() + 1).unwrap(),
            FileTime::UNIX_EPOCH + Duration::from_secs(1)
        );
        assert_eq!(
            FileTime::from_unix_time_secs(910_692_730_085).unwrap(),
            FileTime::SIGNED_MAX - Duration::from_nanos(477_580_700)
        );
        assert_eq!(
            FileTime::from_unix_time_secs(1_833_029_933_770).unwrap(),
            FileTime::MAX - Duration::from_nanos(955_161_500)
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_secs_roundtrip(#[strategy(-11_644_473_600..=1_833_029_933_770_i64)] ts: i64) {
        prop_assert!(FileTime::from_unix_time_secs(ts).is_ok());
    }

    #[test]
    fn from_unix_time_secs_with_too_big_date_time() {
        assert_eq!(
            FileTime::from_unix_time_secs(1_833_029_933_771).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time_secs(i64::MAX).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_secs_with_too_big_date_time_roundtrip(
        #[strategy(1_833_029_933_771_i64..)] ts: i64,
    ) {
        prop_assert_eq!(
            FileTime::from_unix_time_secs(ts).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
    }

    #[test]
    fn from_unix_time_millis_before_nt_time_epoch() {
        assert_eq!(
            FileTime::from_unix_time_millis(-11_644_473_600_001).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time_millis(i64::MIN).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_millis_before_nt_time_epoch_roundtrip(
        #[strategy(..=-11_644_473_600_001_i64)] ts: i64,
    ) {
        prop_assert_eq!(
            FileTime::from_unix_time_millis(ts).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
    }

    #[test]
    fn from_unix_time_millis() {
        assert_eq!(
            FileTime::from_unix_time_millis(-11_644_473_600_000).unwrap(),
            FileTime::NT_TIME_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_millis(-11_644_473_599_999).unwrap(),
            FileTime::new(10000)
        );
        assert_eq!(
            FileTime::from_unix_time_millis(i64::default() - 1).unwrap(),
            FileTime::UNIX_EPOCH - Duration::from_millis(1)
        );
        assert_eq!(
            FileTime::from_unix_time_millis(i64::default()).unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_millis(i64::default() + 1).unwrap(),
            FileTime::UNIX_EPOCH + Duration::from_millis(1)
        );
        assert_eq!(
            FileTime::from_unix_time_millis(910_692_730_085_477).unwrap(),
            FileTime::SIGNED_MAX - Duration::from_nanos(580_700)
        );
        assert_eq!(
            FileTime::from_unix_time_millis(1_833_029_933_770_955).unwrap(),
            FileTime::MAX - Duration::from_nanos(161_500)
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_millis_roundtrip(
        #[strategy(-11_644_473_600_000..=1_833_029_933_770_955_i64)] ts: i64,
    ) {
        prop_assert!(FileTime::from_unix_time_millis(ts).is_ok());
    }

    #[test]
    fn from_unix_time_millis_with_too_big_date_time() {
        assert_eq!(
            FileTime::from_unix_time_millis(1_833_029_933_770_956).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time_millis(i64::MAX).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_millis_with_too_big_date_time_roundtrip(
        #[strategy(1_833_029_933_770_956_i64..)] ts: i64,
    ) {
        prop_assert_eq!(
            FileTime::from_unix_time_millis(ts).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
    }

    #[test]
    fn from_unix_time_micros_before_nt_time_epoch() {
        assert_eq!(
            FileTime::from_unix_time_micros(-11_644_473_600_000_001).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time_micros(i64::MIN).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_micros_before_nt_time_epoch_roundtrip(
        #[strategy(..=-11_644_473_600_000_001_i64)] ts: i64,
    ) {
        prop_assert_eq!(
            FileTime::from_unix_time_micros(ts).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
    }

    #[test]
    fn from_unix_time_micros() {
        assert_eq!(
            FileTime::from_unix_time_micros(-11_644_473_600_000_000).unwrap(),
            FileTime::NT_TIME_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_micros(-11_644_473_599_999_999).unwrap(),
            FileTime::new(10)
        );
        assert_eq!(
            FileTime::from_unix_time_micros(i64::default() - 1).unwrap(),
            FileTime::UNIX_EPOCH - Duration::from_micros(1)
        );
        assert_eq!(
            FileTime::from_unix_time_micros(i64::default()).unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_micros(i64::default() + 1).unwrap(),
            FileTime::UNIX_EPOCH + Duration::from_micros(1)
        );
        assert_eq!(
            FileTime::from_unix_time_micros(910_692_730_085_477_580).unwrap(),
            FileTime::SIGNED_MAX - Duration::from_nanos(700)
        );
        assert_eq!(
            FileTime::from_unix_time_micros(1_833_029_933_770_955_161).unwrap(),
            FileTime::MAX - Duration::from_nanos(500)
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_micros_roundtrip(
        #[strategy(-11_644_473_600_000_000..=1_833_029_933_770_955_161_i64)] ts: i64,
    ) {
        prop_assert!(FileTime::from_unix_time_micros(ts).is_ok());
    }

    #[test]
    fn from_unix_time_micros_with_too_big_date_time() {
        assert_eq!(
            FileTime::from_unix_time_micros(1_833_029_933_770_955_162).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time_micros(i64::MAX).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_micros_with_too_big_date_time_roundtrip(
        #[strategy(1_833_029_933_770_955_162_i64..)] ts: i64,
    ) {
        prop_assert_eq!(
            FileTime::from_unix_time_micros(ts).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
    }

    #[test]
    fn from_unix_time_nanos_before_nt_time_epoch() {
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_600_000_000_100).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_600_000_000_099).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_600_000_000_001).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(i128::MIN).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_nanos_before_nt_time_epoch_roundtrip(
        #[strategy(..=-11_644_473_600_000_000_001_i128)] ts: i128,
    ) {
        prop_assert_eq!(
            FileTime::from_unix_time_nanos(ts).unwrap_err(),
            FileTimeRangeErrorKind::Negative.into()
        );
    }

    #[test]
    fn from_unix_time_nanos() {
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_600_000_000_000).unwrap(),
            FileTime::NT_TIME_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_599_999_999_999).unwrap(),
            FileTime::NT_TIME_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_599_999_999_901).unwrap(),
            FileTime::NT_TIME_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_599_999_999_900).unwrap(),
            FileTime::new(1)
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_599_000_000_100).unwrap(),
            FileTime::new(FILE_TIMES_PER_SEC - 1)
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_599_000_000_099).unwrap(),
            FileTime::new(FILE_TIMES_PER_SEC - 1)
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_599_000_000_001).unwrap(),
            FileTime::new(FILE_TIMES_PER_SEC - 1)
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(-11_644_473_599_000_000_000).unwrap(),
            FileTime::new(FILE_TIMES_PER_SEC)
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(i128::default() - 100).unwrap(),
            FileTime::UNIX_EPOCH - Duration::from_nanos(100)
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(i128::default() - 99).unwrap(),
            FileTime::UNIX_EPOCH - Duration::from_nanos(100)
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(i128::default() - 1).unwrap(),
            FileTime::UNIX_EPOCH - Duration::from_nanos(100)
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(i128::default()).unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(i128::default() + 1).unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(i128::default() + 99).unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(i128::default() + 100).unwrap(),
            FileTime::UNIX_EPOCH + Duration::from_nanos(100)
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(910_692_730_085_477_580_700).unwrap(),
            FileTime::SIGNED_MAX
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(1_833_029_933_770_955_161_500).unwrap(),
            FileTime::MAX
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(1_833_029_933_770_955_161_501).unwrap(),
            FileTime::MAX
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(1_833_029_933_770_955_161_599).unwrap(),
            FileTime::MAX
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_nanos_roundtrip(
        #[strategy(-11_644_473_600_000_000_000..=1_833_029_933_770_955_161_599_i128)] ts: i128,
    ) {
        prop_assert!(FileTime::from_unix_time_nanos(ts).is_ok());
    }

    #[test]
    fn from_unix_time_nanos_with_too_big_date_time() {
        assert_eq!(
            FileTime::from_unix_time_nanos(1_833_029_933_770_955_161_600).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
        assert_eq!(
            FileTime::from_unix_time_nanos(i128::MAX).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn from_unix_time_nanos_with_too_big_date_time_roundtrip(
        #[strategy(1_833_029_933_770_955_161_600_i128..)] ts: i128,
    ) {
        prop_assert_eq!(
            FileTime::from_unix_time_nanos(ts).unwrap_err(),
            FileTimeRangeErrorKind::Overflow.into()
        );
    }

    #[test]
    fn to_unix_time() {
        assert_eq!(
            FileTime::NT_TIME_EPOCH.to_unix_time(),
            (-11_644_473_600, u32::MIN)
        );
        assert_eq!(FileTime::new(1).to_unix_time(), (-11_644_473_600, 100));
        assert_eq!(
            FileTime::new(FILE_TIMES_PER_SEC - 1).to_unix_time(),
            (-11_644_473_600, NANOS_PER_SEC - 100)
        );
        assert_eq!(
            FileTime::new(FILE_TIMES_PER_SEC).to_unix_time(),
            (-11_644_473_599, u32::MIN)
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_nanos(100)).to_unix_time(),
            (i64::default() - 1, NANOS_PER_SEC - 100)
        );
        assert_eq!(
            FileTime::UNIX_EPOCH.to_unix_time(),
            (i64::default(), u32::MIN)
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_nanos(100)).to_unix_time(),
            (i64::default(), 100)
        );
        assert_eq!(
            FileTime::SIGNED_MAX.to_unix_time(),
            (910_692_730_085, 477_580_700)
        );
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(100)).to_unix_time(),
            (1_833_029_933_770, 955_161_400)
        );
        assert_eq!(
            FileTime::MAX.to_unix_time(),
            (1_833_029_933_770, 955_161_500)
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn to_unix_time_roundtrip(ft: FileTime) {
        let ts = ft.to_unix_time();
        prop_assert!((-11_644_473_600..=1_833_029_933_770).contains(&ts.0));
        prop_assert!(ts.1 < NANOS_PER_SEC);
    }

    #[test]
    const fn to_unix_time_is_const_fn() {
        const _: (i64, u32) = FileTime::UNIX_EPOCH.to_unix_time();
    }

    #[test]
    fn to_unix_time_secs() {
        assert_eq!(FileTime::NT_TIME_EPOCH.to_unix_time_secs(), -11_644_473_600);
        assert_eq!(FileTime::new(1).to_unix_time_secs(), -11_644_473_600);
        assert_eq!(
            FileTime::new(FILE_TIMES_PER_SEC - 1).to_unix_time_secs(),
            -11_644_473_600
        );
        assert_eq!(
            FileTime::new(FILE_TIMES_PER_SEC).to_unix_time_secs(),
            -11_644_473_599
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_secs(1)).to_unix_time_secs(),
            i64::default() - 1
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_nanos(999_999_900)).to_unix_time_secs(),
            i64::default() - 1
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_nanos(100)).to_unix_time_secs(),
            i64::default() - 1
        );
        assert_eq!(FileTime::UNIX_EPOCH.to_unix_time_secs(), i64::default());
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_nanos(100)).to_unix_time_secs(),
            i64::default()
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_nanos(999_999_900)).to_unix_time_secs(),
            i64::default()
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_secs(1)).to_unix_time_secs(),
            i64::default() + 1
        );
        assert_eq!(FileTime::SIGNED_MAX.to_unix_time_secs(), 910_692_730_085);
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(955_161_600)).to_unix_time_secs(),
            1_833_029_933_769
        );
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(955_161_500)).to_unix_time_secs(),
            1_833_029_933_770
        );
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(955_161_400)).to_unix_time_secs(),
            1_833_029_933_770
        );
        assert_eq!(FileTime::MAX.to_unix_time_secs(), 1_833_029_933_770);
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn to_unix_time_secs_roundtrip(ft: FileTime) {
        let ts = ft.to_unix_time_secs();
        prop_assert!((-11_644_473_600..=1_833_029_933_770).contains(&ts));
    }

    #[test]
    const fn to_unix_time_secs_is_const_fn() {
        const _: i64 = FileTime::UNIX_EPOCH.to_unix_time_secs();
    }

    #[test]
    fn to_unix_time_millis() {
        assert_eq!(
            FileTime::NT_TIME_EPOCH.to_unix_time_millis(),
            -11_644_473_600_000
        );
        assert_eq!(FileTime::new(1).to_unix_time_millis(), -11_644_473_600_000);
        assert_eq!(
            FileTime::new(9999).to_unix_time_millis(),
            -11_644_473_600_000
        );
        assert_eq!(
            FileTime::new(10000).to_unix_time_millis(),
            -11_644_473_599_999
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_millis(1)).to_unix_time_millis(),
            i64::default() - 1
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_nanos(999_900)).to_unix_time_millis(),
            i64::default() - 1
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_nanos(100)).to_unix_time_millis(),
            i64::default() - 1
        );
        assert_eq!(FileTime::UNIX_EPOCH.to_unix_time_millis(), i64::default());
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_nanos(999_900)).to_unix_time_millis(),
            i64::default()
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_nanos(100)).to_unix_time_millis(),
            i64::default()
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_millis(1)).to_unix_time_millis(),
            i64::default() + 1
        );
        assert_eq!(
            FileTime::SIGNED_MAX.to_unix_time_millis(),
            910_692_730_085_477
        );
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(161_600)).to_unix_time_millis(),
            1_833_029_933_770_954
        );
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(161_500)).to_unix_time_millis(),
            1_833_029_933_770_955
        );
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(161_400)).to_unix_time_millis(),
            1_833_029_933_770_955
        );
        assert_eq!(FileTime::MAX.to_unix_time_millis(), 1_833_029_933_770_955);
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn to_unix_time_millis_roundtrip(ft: FileTime) {
        let ts = ft.to_unix_time_millis();
        prop_assert!((-11_644_473_600_000..=1_833_029_933_770_955).contains(&ts));
    }

    #[test]
    const fn to_unix_time_millis_is_const_fn() {
        const _: i64 = FileTime::UNIX_EPOCH.to_unix_time_millis();
    }

    #[test]
    fn to_unix_time_micros() {
        assert_eq!(
            FileTime::NT_TIME_EPOCH.to_unix_time_micros(),
            -11_644_473_600_000_000
        );
        assert_eq!(
            FileTime::new(1).to_unix_time_micros(),
            -11_644_473_600_000_000
        );
        assert_eq!(
            FileTime::new(9).to_unix_time_micros(),
            -11_644_473_600_000_000
        );
        assert_eq!(
            FileTime::new(10).to_unix_time_micros(),
            -11_644_473_599_999_999
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_micros(1)).to_unix_time_micros(),
            i64::default() - 1
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_nanos(900)).to_unix_time_micros(),
            i64::default() - 1
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_nanos(100)).to_unix_time_micros(),
            i64::default() - 1
        );
        assert_eq!(FileTime::UNIX_EPOCH.to_unix_time_micros(), i64::default());
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_nanos(100)).to_unix_time_micros(),
            i64::default()
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_nanos(900)).to_unix_time_micros(),
            i64::default()
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_micros(1)).to_unix_time_micros(),
            i64::default() + 1
        );
        assert_eq!(
            FileTime::SIGNED_MAX.to_unix_time_micros(),
            910_692_730_085_477_580
        );
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(600)).to_unix_time_micros(),
            1_833_029_933_770_955_160
        );
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(500)).to_unix_time_micros(),
            1_833_029_933_770_955_161
        );
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(400)).to_unix_time_micros(),
            1_833_029_933_770_955_161
        );
        assert_eq!(
            FileTime::MAX.to_unix_time_micros(),
            1_833_029_933_770_955_161
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn to_unix_time_micros_roundtrip(ft: FileTime) {
        let ts = ft.to_unix_time_micros();
        prop_assert!((-11_644_473_600_000_000..=1_833_029_933_770_955_161).contains(&ts));
    }

    #[test]
    const fn to_unix_time_micros_is_const_fn() {
        const _: i64 = FileTime::UNIX_EPOCH.to_unix_time_micros();
    }

    #[test]
    fn to_unix_time_nanos() {
        assert_eq!(
            FileTime::NT_TIME_EPOCH.to_unix_time_nanos(),
            -11_644_473_600_000_000_000
        );
        assert_eq!(
            FileTime::new(1).to_unix_time_nanos(),
            -11_644_473_599_999_999_900
        );
        assert_eq!(
            FileTime::new(FILE_TIMES_PER_SEC - 1).to_unix_time_nanos(),
            -11_644_473_599_000_000_100
        );
        assert_eq!(
            FileTime::new(FILE_TIMES_PER_SEC).to_unix_time_nanos(),
            -11_644_473_599_000_000_000
        );
        assert_eq!(
            (FileTime::UNIX_EPOCH - Duration::from_nanos(100)).to_unix_time_nanos(),
            i128::default() - 100
        );
        assert_eq!(FileTime::UNIX_EPOCH.to_unix_time_nanos(), i128::default());
        assert_eq!(
            (FileTime::UNIX_EPOCH + Duration::from_nanos(100)).to_unix_time_nanos(),
            i128::default() + 100
        );
        assert_eq!(
            FileTime::SIGNED_MAX.to_unix_time_nanos(),
            910_692_730_085_477_580_700
        );
        assert_eq!(
            (FileTime::MAX - Duration::from_nanos(100)).to_unix_time_nanos(),
            1_833_029_933_770_955_161_400
        );
        assert_eq!(
            FileTime::MAX.to_unix_time_nanos(),
            1_833_029_933_770_955_161_500
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn to_unix_time_nanos_roundtrip(ft: FileTime) {
        let ts = ft.to_unix_time_nanos();
        prop_assert!((-11_644_473_600_000_000_000..=1_833_029_933_770_955_161_500).contains(&ts));
    }

    #[test]
    const fn to_unix_time_nanos_is_const_fn() {
        const _: i128 = FileTime::UNIX_EPOCH.to_unix_time_nanos();
    }
}
