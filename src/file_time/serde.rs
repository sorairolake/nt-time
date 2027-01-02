// SPDX-FileCopyrightText: 2023 Shun Sakai
//
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! [Serde] support for [`FileTime`](super::FileTime).
//!
//! [Serde]: https://serde.rs/

#[cfg(test)]
mod tests {
    #[cfg(feature = "std")]
    use proptest::prop_assert_eq;
    use serde_test::Token;
    #[cfg(feature = "std")]
    use test_strategy::proptest;

    use super::super::FileTime;

    #[test]
    fn serde() {
        serde_test::assert_tokens(
            &FileTime::NT_TIME_EPOCH,
            &[
                Token::U64(u64::MIN),
            ],
        );
        serde_test::assert_tokens(
            &FileTime::UNIX_EPOCH,
            &[
                Token::U64(116_444_736_000_000_000),
            ],
        );
        serde_test::assert_tokens(
            &FileTime::MAX,
            &[
                Token::U64(u64::MAX),
            ],
        );
    }

    #[test]
    fn deserialize_error() {
        serde_test::assert_de_tokens_error::<FileTime>(
            &[
                Token::BorrowedStr("FileTime"),
            ],
            r#"invalid type: string "FileTime", expected u64"#,
        );
        serde_test::assert_de_tokens_error::<FileTime>(
            &[
                Token::Bool(bool::default()),
            ],
            "invalid type: boolean `false`, expected u64",
        );
        serde_test::assert_de_tokens_error::<FileTime>(
            &[
                Token::I64(i64::MIN),
            ],
            "invalid value: integer `-9223372036854775808`, expected u64",
        );
    }

    #[test]
    fn serde_optional() {
        serde_test::assert_tokens(
            &Some(FileTime::NT_TIME_EPOCH),
            &[
                Token::Some,
                Token::U64(u64::MIN),
            ],
        );
        serde_test::assert_tokens(
            &Some(FileTime::UNIX_EPOCH),
            &[
                Token::Some,
                Token::U64(116_444_736_000_000_000),
            ],
        );
        serde_test::assert_tokens(
            &Some(FileTime::MAX),
            &[
                Token::Some,
                Token::U64(u64::MAX),
            ],
        );
        serde_test::assert_tokens(
            &None::<FileTime>,
            &[
                Token::None,
            ],
        );
    }

    #[test]
    fn deserialize_optional_error() {
        serde_test::assert_de_tokens_error::<Option<FileTime>>(
            &[
                Token::BorrowedStr("FileTime"),
            ],
            r#"invalid type: string "FileTime", expected option"#,
        );
        serde_test::assert_de_tokens_error::<Option<FileTime>>(
            &[
                Token::Some,
                Token::BorrowedStr("FileTime"),
            ],
            r#"invalid type: string "FileTime", expected u64"#,
        );
        serde_test::assert_de_tokens_error::<Option<FileTime>>(
            &[
                Token::Some,
                Token::Bool(bool::default()),
            ],
            "invalid type: boolean `false`, expected u64",
        );
        serde_test::assert_de_tokens_error::<Option<FileTime>>(
            &[
                Token::Some,
                Token::I64(i64::MIN),
            ],
            "invalid value: integer `-9223372036854775808`, expected u64",
        );
    }

    #[test]
    fn serialize_json() {
        assert_eq!(
            serde_json::to_string(&FileTime::NT_TIME_EPOCH)
            .unwrap(),
            "0"
        );
        assert_eq!(
            serde_json::to_string(&FileTime::UNIX_EPOCH)
            .unwrap(),
            "116444736000000000"
        );
        assert_eq!(
            serde_json::to_string(&FileTime::MAX)
            .unwrap(),
            "18446744073709551615"
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn serialize_json_roundtrip(raw: u64) {
        let ft = FileTime::new(raw);
        let json = serde_json::to_string(&ft).unwrap();
        prop_assert_eq!(json, format!("{raw}"));
    }

    #[test]
    fn serialize_optional_json() {
        assert_eq!(
            serde_json::to_string(&Some(FileTime::NT_TIME_EPOCH))
            .unwrap(),
            "0"
        );
        assert_eq!(
            serde_json::to_string(&Some(FileTime::UNIX_EPOCH))
            .unwrap(),
            "116444736000000000"
        );
        assert_eq!(
            serde_json::to_string(&Some(FileTime::MAX))
            .unwrap(),
            "18446744073709551615"
        );
        assert_eq!(
            serde_json::to_string(&None::<FileTime>).unwrap(),
            "null"
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn serialize_optional_json_roundtrip(raw: Option<u64>) {
        let ft = raw.map(FileTime::new);
        let json = serde_json::to_string(&ft).unwrap();
        if let Some(r) = raw {
            prop_assert_eq!(json, format!("{r}"));
        } else {
            prop_assert_eq!(json, "null");
        }
    }

    #[test]
    fn deserialize_json() {
        assert_eq!(
            serde_json::from_str::<FileTime>("0").unwrap(),
            FileTime::NT_TIME_EPOCH
        );
        assert_eq!(
            serde_json::from_str::<FileTime>("116444736000000000").unwrap(),
            FileTime::UNIX_EPOCH
        );
        assert_eq!(
            serde_json::from_str::<FileTime>("18446744073709551615").unwrap(),
            FileTime::MAX
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn deserialize_json_roundtrip(raw: u64) {
        let json = format!("{raw}");
        let ft = serde_json::from_str::<FileTime>(&json).unwrap();
        prop_assert_eq!(ft, FileTime::new(raw));
    }

    #[test]
    fn deserialize_optional_json() {
        assert_eq!(
            serde_json::from_str::<Option<FileTime>>("0").unwrap(),
            Some(FileTime::NT_TIME_EPOCH)
        );
        assert_eq!(
            serde_json::from_str::<Option<FileTime>>("116444736000000000").unwrap(),
            Some(FileTime::UNIX_EPOCH)
        );
        assert_eq!(
            serde_json::from_str::<Option<FileTime>>("18446744073709551615").unwrap(),
            Some(FileTime::MAX)
        );
        assert_eq!(
            serde_json::from_str::<Option<FileTime>>("null").unwrap(),
            None::<FileTime>
        );
    }

    #[cfg(feature = "std")]
    #[proptest]
    fn deserialize_optional_json_roundtrip(raw: Option<u64>) {
        let json = if let Some(r) = raw {
            format!("{r}")
        } else {
            "null".into()
        };
        let ft = serde_json::from_str::<Option<FileTime>>(&json).unwrap();
        prop_assert_eq!(ft, raw.map(FileTime::new));
    }
}
