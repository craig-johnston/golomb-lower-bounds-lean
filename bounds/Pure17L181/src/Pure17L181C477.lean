import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21814 : Forces 17 181 12 [1,3,0,0,0,0,6,0,9,10,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4c9683954cf34618830c2),(4,p 0x10c309ab50c5a4b96839544f34618830c2),(12,p 0x10c2e9ab50c5a4b94839344f34518828c2),(8,p 0x10b6c98b50b5a4a9283913cb24418820c2),(4,p 0x6d964b5a8890838f3491c318818c2),(2,p 0x6d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step21815 : Forces 17 181 12 [1,3,11,0,0,0,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step21816 : Forces 17 181 12 [1,3,0,11,0,0,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x8616cc5a862d25ca41c99e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step41889 : Forces 17 181 13 [1,3,0,0,11,0,6,0,9,10,0,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step41890 : Forces 17 181 13 [1,3,12,0,11,0,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step41891 : Forces 17 181 13 [1,3,0,12,11,0,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(208,p 0x430ba6ad431692e5a0e4c8314398834518828c2),(417,p 0x430ba6ad431692e520e4c8314398834518828c2),(208,p 0x430b662d431692e520e4c831439882c518828c2),(209,p 0x42eb262d431692a520e44731439882c518828c2),(416,p 0xb5ac318c)] ?_
  decide +kernel

theorem step41892 : Forces 17 181 13 [1,3,0,0,11,12,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(249,p 0x430c282d43969325a0e2d061482933c718838c2),(166,p 0x430ba6ad431692e520e250610828f34518828c2),(290,p 0x430b662d431692e520e250610828f2c518828c2),(42,p 0x10b6c96b50b5a4992838b1c318818c2),(83,p 0x10b2c96b50b5a4990838b1c318818c2),(539,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step41893 : Forces 17 181 13 [1,3,0,0,11,0,6,12,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(91,p 0x430c282d4356918b40c59cb9462933c618830c2),(91,p 0x2185d356a18b48b5a0a92628f34518828c2),(273,p 0x2185d356a18b48b5a0990628f34518828c2),(90,p 0x2185b316a18b48b5a0990628f2c518828c2),(728,p 0x10b6c98b50b5a488e628b24418820c2),(545,p 0x6318)] ?_
  decide +kernel

theorem step80030 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,10,12,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step80031 : Forces 17 181 15 [1,3,14,0,11,0,6,0,9,10,12,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step80032 : Forces 17 181 15 [1,3,0,14,11,0,6,0,9,10,12,0,0,8,5,2] [] Required := by
  refine priced 10003 [(130,p 0x2185062c83143989325a0e5ca31449883c718838c2),(476,p 0x2184d62c631431892e520e4c831439882c518828c2),(390,p 0x217cd62c631431892a520e44731439882c518828c2),(43,p 0x85b318b264a0e3c7314318824418820c2),(43,p 0xd6b4318c)] ?_
  decide +kernel

theorem step80033 : Forces 17 181 15 [1,3,0,0,11,14,6,0,9,10,12,0,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step80034 : Forces 17 181 15 [1,3,0,0,11,0,6,14,9,10,12,0,0,8,5,2] [] Required := by
  refine priced 10001 [(455,p 0x861398b1ac50c624a92628f34518828c2),(454,p 0x861398b18c50c624990628f2c518828c2),(455,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step80035 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,10,12,14,0,8,5,2] [] Required := by
  refine priced 10003 [(282,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(94,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(375,p 0x8506b06b565ca41c98e628f2c518828c2),(517,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step80036 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,10,12,0,14,8,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step63885 : Forces 17 181 14 [1,3,0,0,11,0,6,0,9,10,12,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80031⟩, step80032⟩, True.intro⟩, step80033⟩, True.intro⟩, step80034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80035⟩, step80036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41894 : Forces 17 181 13 [1,3,0,0,11,0,6,0,9,10,12,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63885
  decide +kernel

theorem step80037 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,10,0,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step80038 : Forces 17 181 15 [1,3,14,0,11,0,6,0,9,10,0,12,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac3662d431692a520e4c831478a41852082902),(714,p 0x2141ac3662d431692a520e44731468a41852082902),(358,p 0x35ad16b588420318c),(1428,p 0x16b588420318c),(714,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80039 : Forces 17 181 15 [1,3,0,14,11,0,6,0,9,10,0,12,0,8,5,2] [] Required := by
  refine priced 10001 [(83,p 0x2141ac426ad43169325a0e54931441883c718838c2),(539,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(249,p 0x2141ac3662d431692e520e4c831439882c518828c2),(125,p 0x2139ac3262d431692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step80040 : Forces 17 181 15 [1,3,0,0,11,14,6,0,9,10,0,12,0,8,5,2] [] Required := by
  refine priced 9996 [(185,p 0x2141ac4282d4416932620e2d061482913c718838c2),(648,p 0x2141ac3662d431692a520e250610828f2c518828c2),(371,p 0x6b5a64b5a889083891c318818c2),(92,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step80041 : Forces 17 181 15 [1,3,0,0,11,0,6,14,9,10,0,12,0,8,5,2] [] Required := by
  refine priced 9999 [(238,p 0x2141ac426ad4316916b40b59ca92628f2c518828c2),(714,p 0x2141ac3662d4316916b40b59c990628f2c518828c2),(238,p 0x1ad68b5ac78c62891c318818c2),(239,p 0x6b5a2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step126540 : Forces 17 181 17 [1,3,0,0,11,0,6,0,9,10,14,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step126541 : Forces 17 181 17 [1,3,16,0,11,0,6,0,9,10,14,12,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step126542 : Forces 17 181 17 [1,3,0,16,11,0,6,0,9,10,14,12,0,8,5,2] [] Required := by
  refine priced 99 [(2,p 0x10a0d6106ac835435a932620e54a31441883c718838c2),(3,p 0x42835835ab2e5a0e4c831439882c518828c2),(4,p 0x42835835ab2a520e44731439882c518828c2),(2,p 0x1ad69121071e318a1c318818c2)] ?_
  decide +kernel

theorem step126543 : Forces 17 181 17 [1,3,0,0,11,16,6,0,9,10,14,12,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step126544 : Forces 17 181 17 [1,3,0,0,11,0,6,16,9,10,14,12,0,8,5,2] [] Required := by
  refine priced 10003 [(57,p 0x42835841ab20d50e6a4b9462913c718838c2),(199,p 0x2141ac20d58d6a8992628f2c518828c2),(656,p 0x10a0d60d6ac990628f2c518828c2),(484,p 0x35ad0e63091c318818c2)] ?_
  decide +kernel

theorem step126545 : Forces 17 181 17 [1,3,0,0,11,0,6,0,9,10,14,12,16,8,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step100440 : Forces 17 181 16 [1,3,0,0,11,0,6,0,9,10,14,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step126540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126541⟩, step126542⟩, True.intro⟩, step126543⟩, True.intro⟩, step126544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80042 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,10,14,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100440
  decide +kernel

theorem step80043 : Forces 17 181 15 [1,3,0,0,11,0,6,0,9,10,0,12,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step63886 : Forces 17 181 14 [1,3,0,0,11,0,6,0,9,10,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step80037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80038⟩, step80039⟩, True.intro⟩, step80040⟩, True.intro⟩, step80041⟩, True.intro⟩, True.intro⟩, step80042⟩, True.intro⟩, step80043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41895 : Forces 17 181 13 [1,3,0,0,11,0,6,0,9,10,0,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63886
  decide +kernel

theorem step41896 : Forces 17 181 13 [1,3,0,0,11,0,6,0,9,10,0,0,12,8,5,2] [] Required := by
  refine priced 10004 [(824,p 0x2174d5a862d25ca41c990628f34518828c2),(117,p 0x1b64b5a85ad24c941c78e628b1c318818c2),(118,p 0x1964b5a85ad24c941c78e628b1c318818c2),(117,p 0x195cb5a85ad24c941c78c628b1c318818c2),(118,p 0xcae5ad444841c78c62891c318818c2),(118,p 0x325ad621080c63091c318818c2),(117,p 0x5ad6)] ?_
  decide +kernel

theorem step21817 : Forces 17 181 12 [1,3,0,0,11,0,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41890⟩, step41891⟩, True.intro⟩, step41892⟩, True.intro⟩, step41893⟩, True.intro⟩, True.intro⟩, step41894⟩, step41895⟩, step41896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21818 : Forces 17 181 12 [1,3,0,0,0,11,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 73 [(1,p 0x8618505a872d264c41c5a0c5533c718838c2),(1,p 0x8618505a872d264c41c5a0c5513c718838c2),(1,p 0x8616cc5a862d254a41c4a0c44f2c518828c2),(4,p 0x85d64c5a85ad254941c420c3cd24418820c2),(3,p 0x1b64b5ac42102c91c318818c2),(1,p 0x1b64b5ac59218c6)] ?_
  decide +kernel

theorem step21819 : Forces 17 181 12 [1,3,0,0,0,0,6,11,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 34 [(1,p 0x86184d5a862d2316816b3954cf34618830c2),(1,p 0x430ba6ad4316916b41344f34518828c2),(2,p 0x216d9316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step41897 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,10,11,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step41898 : Forces 17 181 13 [1,3,12,0,0,0,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step41899 : Forces 17 181 13 [1,3,0,12,0,0,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(222,p 0x430a0c5906286b1264c41cba641483c718838c2),(445,p 0x4309ac58c62863125ca41c99e39482c518828c2),(222,p 0x216cc62c631454941c89e314824418820c2),(222,p 0x216cc62c63144c941c79e294824418820c2)] ?_
  decide +kernel

theorem step80044 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,10,11,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step80045 : Forces 17 181 15 [1,3,14,0,12,0,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step80046 : Forces 17 181 15 [1,3,0,14,12,0,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(222,p 0x2185062c8314398932620e5ca31449883c718838c2),(445,p 0x2184d62c631431892e520e4c731439882c518828c2),(222,p 0x85b318b18c51325071e398a24418820c2),(222,p 0x859318b18c51325071e398a24418820c2)] ?_
  decide +kernel

theorem step80047 : Forces 17 181 15 [1,3,0,0,12,14,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(392,p 0x2185062c83143589325a0e2d061482913c718838c2),(66,p 0x2185062c731435892e5a0e29061282913c718838c2),(65,p 0x2185062c6b1431892e5a0e29061282913c718838c2),(392,p 0x1f64c62c990838b1c318818c2),(327,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step80048 : Forces 17 181 15 [1,3,0,0,12,0,6,14,9,10,11,0,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step80049 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,10,11,14,0,8,5,2] [] Required := by
  refine priced 10003 [(282,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(94,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(375,p 0x8506b06b565ca41c98e628f2c518828c2),(517,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step80050 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,10,11,0,14,8,5,2] [] Required := by
  refine priced 10003 [(435,p 0x10a0c58e62863125cb41c990628f2c518828c2),(507,p 0x3663164c941c78e628b24418820c2),(145,p 0x3663164c941c78e628b1c318818c2),(217,p 0x3663164c841c78e628b1c318818c2),(653,p 0x3263164c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step63887 : Forces 17 181 14 [1,3,0,0,12,0,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80045⟩, step80046⟩, True.intro⟩, step80047⟩, True.intro⟩, step80048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80049⟩, step80050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41900 : Forces 17 181 13 [1,3,0,0,12,0,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63887
  decide +kernel

theorem step41901 : Forces 17 181 13 [1,3,0,0,0,12,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x430a0c590628731264c41c5a0c5533c718838c2),(1,p 0x430a0c5906286b1264b41c5a0c4d13c718838c2),(3,p 0x216cc62c63144c941c420c3cb24418820c2),(1,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step41902 : Forces 17 181 13 [1,3,0,0,0,0,6,12,9,10,11,0,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step41903 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,10,11,12,0,8,5,2] [] Required := by
  refine priced 51 [(2,p 0x42835841ab20d50e6a4c9883974d13c718838c2),(1,p 0x2141ac1cd58d6a8b9483933cf2c518828c2),(1,p 0x74d6b0992838f34b24418820c2),(1,p 0xd6b4990838d2c91c318818c2),(1,p 0x10840d2c91c318818c2)] ?_
  decide +kernel

theorem step41904 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,10,11,0,12,8,5,2] [] Required := by
  refine priced 10003 [(232,p 0x21418b1cc50d624b9683954cf34518828c2),(154,p 0x21398b1ac50c624b94839344f34518828c2),(232,p 0x21398b1ac50c624b94839344f2c518828c2),(386,p 0xd98c58c628a9283913cb24418820c2),(77,p 0x6cc62c992838f3cb1c318818c2),(502,p 0x318c10840d2c91c318818c2),(849,p 0x6962108)] ?_
  decide +kernel

theorem step21820 : Forces 17 181 12 [1,3,0,0,0,0,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41898⟩, step41899⟩, step41900⟩, step41901⟩, True.intro⟩, step41902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41903⟩, step41904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41905 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,10,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step41906 : Forces 17 181 13 [1,3,12,0,0,0,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step41907 : Forces 17 181 13 [1,3,0,12,0,0,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(128,p 0x4283588505a872d264c41cba641483c718838c2),(769,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(129,p 0x42735864c5a862d254941c89e314824418820c2),(128,p 0x325ad421081e294a1c318818c2)] ?_
  decide +kernel

theorem step80051 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,10,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step80052 : Forces 17 181 15 [1,3,14,0,12,0,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac3662d431692a520e4c831478a41852082902),(714,p 0x2141ac3662d431692a520e44731468a41852082902),(358,p 0x35ad16b588420318c),(1428,p 0x16b588420318c),(714,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80053 : Forces 17 181 15 [1,3,0,14,12,0,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731439882c518828c2),(741,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80054 : Forces 17 181 15 [1,3,0,0,12,14,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 9996 [(185,p 0x2141ac4282d4416932620e2d061482913c718838c2),(648,p 0x2141ac3662d431692a520e250610828f2c518828c2),(371,p 0x6b5a64b5a889083891c318818c2),(92,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step80055 : Forces 17 181 15 [1,3,0,0,12,0,6,14,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(238,p 0x2141ac426ad4316916b40b59ca92628f2c518828c2),(714,p 0x2141ac3662d4316916b40b59c990628f2c518828c2),(238,p 0x1ad68b5ac78c62891c318818c2),(239,p 0x6b5a2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step80056 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,10,14,11,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(129,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(384,p 0x8506b073565ca41c98e628f2c518828c2),(128,p 0x6b5a21080e63091c318818c2),(385,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step80057 : Forces 17 181 15 [1,3,0,0,12,0,6,0,9,10,0,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step63888 : Forces 17 181 14 [1,3,0,0,12,0,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step80051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80052⟩, step80053⟩, True.intro⟩, step80054⟩, True.intro⟩, step80055⟩, True.intro⟩, True.intro⟩, step80056⟩, True.intro⟩, step80057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41908 : Forces 17 181 13 [1,3,0,0,12,0,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63888
  decide +kernel

theorem step41909 : Forces 17 181 13 [1,3,0,0,0,12,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(106,p 0x4283588505a872d264c41c5a0c5513c718838c2),(52,p 0x4283588505a86ad264c41c5a0c5513c718838c2),(106,p 0x4283588505a86ad264c41c5a0c4d13c718838c2),(158,p 0x4283586cc5a862d254a41c4a0c44f2c518828c2),(422,p 0x4283586cc5a862d254a41c4a0c3cf2c418820c2),(185,p 0x1ad68b5ac42102c91c318818c2),(369,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step41910 : Forces 17 181 13 [1,3,0,0,0,0,6,12,9,10,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(143,p 0x42835874d5a862d2316818b3954cf34518828c2),(128,p 0x42835874d5a862d2316818b3954cf2c518828c2),(86,p 0x2141ac3a6ad4316916b4154cf2c518828c2),(57,p 0x2141ac3a6ad4316916b41344f2c518828c2),(356,p 0x2141ac3662d4316916b41344f2c518828c2),(15,p 0x10a0d61b316a16b49344b24418820c2),(370,p 0x109ad619316a16b4913cb24418820c2),(15,p 0x109ad619316a16b4913cb24318818c2),(185,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step41911 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,10,12,11,0,8,5,2] [] Required := by
  refine priced 10001 [(235,p 0x42835841ab20d50e6a4c9883975513c718838c2),(118,p 0x2141ac1ed58d6a8b96839544f34518828c2),(353,p 0x10a0d60d6acb9483933cf2c518828c2),(118,p 0x84e6b0a9283913cd24418820c2),(470,p 0x35ad10840d2c91c318818c2)] ?_
  decide +kernel

theorem step41912 : Forces 17 181 13 [1,3,0,0,0,0,6,0,9,10,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4c9683954cf34618830c2),(4,p 0x109ab50c5a4b96839544f34618830c2),(12,p 0xe9ab50c5a4b94839344f34518828c2),(8,p 0xc98b50b5a4a9283913cb24418820c2),(4,p 0x64b5a8890838f3491c318818c2),(2,p 0x2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step21821 : Forces 17 181 12 [1,3,0,0,0,0,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41906⟩, step41907⟩, step41908⟩, step41909⟩, True.intro⟩, step41910⟩, True.intro⟩, True.intro⟩, step41911⟩, True.intro⟩, step41912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21822 : Forces 17 181 12 [1,3,0,0,0,0,6,0,9,10,0,0,11,8,5,2] [] Required := by
  refine collision 8 10 12 14 19 ?_
  decide +kernel

theorem step8989 : Forces 17 181 11 [1,3,0,0,0,0,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21815⟩, step21816⟩, step21817⟩, step21818⟩, True.intro⟩, step21819⟩, True.intro⟩, True.intro⟩, step21820⟩, step21821⟩, step21822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21823 : Forces 17 181 12 [1,3,0,0,0,0,6,0,9,0,10,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c9683954cf34618830c2),(4,p 0x10c283166cc524b96839544f34618830c2),(12,p 0x10c273166cc524b94839344f34518828c2),(8,p 0x10b6631664b524a9283913cb24418820c2),(4,p 0xdb263165ca524890838f3491c318818c2),(2,p 0x366318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step21824 : Forces 17 181 12 [1,3,11,0,0,0,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step41913 : Forces 17 181 13 [1,3,0,11,0,0,6,0,9,0,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step41914 : Forces 17 181 13 [1,3,12,11,0,0,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step41915 : Forces 17 181 13 [1,3,0,11,12,0,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(167,p 0x430a0c59d3549325a0e54931441883c718838c2),(583,p 0x4309cc59931492e520e4c831439882c518828c2),(83,p 0x42e9ac59931492e520e44731439882c518828c2),(125,p 0x42e9ac5992d492a4a0e44731439882c518828c2),(42,p 0x42d98c5992d492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step80058 : Forces 17 181 15 [1,3,0,11,0,12,6,0,9,0,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step80059 : Forces 17 181 15 [1,3,14,11,0,12,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step80060 : Forces 17 181 15 [1,3,0,11,14,12,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10006 [(152,p 0x2185062cd98a4992d0714830941442083c718838c2),(151,p 0x2185062cd98a4972d0714830941442083c718838c2),(152,p 0x10c283166cc524b96838a4184a0a34618830c2),(303,p 0x10c283166cc524b96838a418420a34618830c2)] ?_
  decide +kernel

theorem step80061 : Forces 17 181 15 [1,3,0,11,0,12,6,14,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(81,p 0x2185062cd98a48c5205a8e2d462649483c718838c2),(651,p 0x10c2731664c5245a9029472239482c518828c2),(488,p 0x85b318b325a9229481e294824418820c2),(406,p 0x6318)] ?_
  decide +kernel

theorem step80062 : Forces 17 181 15 [1,3,0,11,0,12,6,0,9,14,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(242,p 0x2185062c8314398932620e2d062649483c718838c2),(61,p 0x2185062c6b1431892e5a0e29062239482c518828c2),(61,p 0x10b66316318a2a4a0e21061e314824418820c2),(848,p 0x10b66316318a264a0e21061e314824418820c2),(61,p 0x10b66316318a264a0e21061e294824418820c2),(485,p 0x6318)] ?_
  decide +kernel

theorem step126546 : Forces 17 181 17 [1,3,0,11,0,12,6,0,9,0,10,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step126547 : Forces 17 181 17 [1,3,16,11,0,12,6,0,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d60d6acc98a495290712830f1ca40a51852882942),(1,p 0x109ad6172d49264a0e21061e2948),(1,p 0xe6b4b94a49321071a2948)] ?_
  decide +kernel

theorem step126548 : Forces 17 181 17 [1,3,0,11,16,12,6,0,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 69 [(1,p 0x10a0d6106acd98a4992d0714830941442083c718838c2),(1,p 0x8506b083566cc524c96838a4184a0a34618830c2),(1,p 0x8506b083566cc524b96838a4184a0a34618830c2),(3,p 0x8506b0735664c524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step126549 : Forces 17 181 17 [1,3,0,11,0,12,6,16,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 10007 [(323,p 0x10a0d6106ace9aa48c520628e2d462649483c718838c2),(430,p 0x42735835ab325a9229481e314824418820c2),(107,p 0x2135ac325a9229481e294824418820c2),(323,p 0x109ad6172d491e294824418820c2)] ?_
  decide +kernel

theorem step153980 : Forces 17 181 18 [1,3,0,11,0,12,6,0,9,16,10,14,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step153981 : Forces 17 181 18 [1,3,17,11,0,12,6,0,9,16,10,14,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x2135ac264a0e21061e3148)] ?_
  decide +kernel

theorem step153982 : Forces 17 181 18 [1,3,0,11,17,12,6,0,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 3 6 9 12 40 ?_
  decide +kernel

theorem step153983 : Forces 17 181 18 [1,3,0,11,0,12,6,17,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step153984 : Forces 17 181 18 [1,3,0,11,0,12,6,0,9,16,10,14,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step126550 : Forces 17 181 17 [1,3,0,11,0,12,6,0,9,16,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step153980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153981⟩, True.intro⟩, step153982⟩, True.intro⟩, True.intro⟩, step153983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126551 : Forces 17 181 17 [1,3,0,11,0,12,6,0,9,0,10,14,16,8,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step100441 : Forces 17 181 16 [1,3,0,11,0,12,6,0,9,0,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step126546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126547⟩, True.intro⟩, step126548⟩, True.intro⟩, True.intro⟩, step126549⟩, True.intro⟩, step126550⟩, True.intro⟩, True.intro⟩, step126551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80063 : Forces 17 181 15 [1,3,0,11,0,12,6,0,9,0,10,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100441
  decide +kernel

theorem step80064 : Forces 17 181 15 [1,3,0,11,0,12,6,0,9,0,10,0,14,8,5,2] [] Required := by
  refine priced 10003 [(93,p 0x10a0c5a13549325a0e2d062a49483c718838c2),(185,p 0x10a0c59b31492e5a0e29062641482c518828c2),(92,p 0x109cc5992d492a4a0e25061e39482c518828c2),(1019,p 0xe9ac5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step63889 : Forces 17 181 14 [1,3,0,11,0,12,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80059⟩, True.intro⟩, step80060⟩, True.intro⟩, True.intro⟩, step80061⟩, True.intro⟩, step80062⟩, True.intro⟩, step80063⟩, step80064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41916 : Forces 17 181 13 [1,3,0,11,0,12,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63889
  decide +kernel

theorem step41917 : Forces 17 181 13 [1,3,0,11,0,0,6,12,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(909,p 0x4309cc599314916a40b51c9a239482c518828c2),(152,p 0x10b263165ca52489e294824418820c2),(151,p 0xeb263165ca524796294824418820c2)] ?_
  decide +kernel

theorem step80065 : Forces 17 181 15 [1,3,0,11,0,0,6,0,9,12,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step80066 : Forces 17 181 15 [1,3,14,11,0,0,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step80067 : Forces 17 181 15 [1,3,0,11,14,0,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(222,p 0x2185062c8314398932620e5ca31449883c718838c2),(445,p 0x2184d62c631431892e520e4c731439882c518828c2),(222,p 0x85b318b18c51325071e398a24418820c2),(222,p 0x859318b18c51325071e398a24418820c2)] ?_
  decide +kernel

theorem step126552 : Forces 17 181 17 [1,3,0,11,0,14,6,0,9,12,10,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step126553 : Forces 17 181 17 [1,3,16,11,0,14,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step126554 : Forces 17 181 17 [1,3,0,11,16,14,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c28316418a1cc499310716830a4144a083c718838c2),(1,p 0x216cc62c631454941c420c24418820c2),(2,p 0x10b66316318a264a0e24418820c2)] ?_
  decide +kernel

theorem step126555 : Forces 17 181 17 [1,3,0,11,0,14,6,16,9,12,10,0,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step153985 : Forces 17 181 18 [1,3,0,11,0,14,6,0,9,12,10,16,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step153986 : Forces 17 181 18 [1,3,17,11,0,14,6,0,9,12,10,16,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step153987 : Forces 17 181 18 [1,3,0,11,17,14,6,0,9,12,10,16,0,8,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step153988 : Forces 17 181 18 [1,3,0,11,0,14,6,17,9,12,10,16,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step153989 : Forces 17 181 18 [1,3,0,11,0,14,6,0,9,12,10,16,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step126556 : Forces 17 181 17 [1,3,0,11,0,14,6,0,9,12,10,16,0,8,5,2] [] Required := by
  refine splitGap ?_ step153985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153986⟩, True.intro⟩, step153987⟩, True.intro⟩, True.intro⟩, step153988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126557 : Forces 17 181 17 [1,3,0,11,0,14,6,0,9,12,10,0,16,8,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step100442 : Forces 17 181 16 [1,3,0,11,0,14,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step126552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126553⟩, True.intro⟩, step126554⟩, True.intro⟩, True.intro⟩, step126555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126556⟩, step126557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80068 : Forces 17 181 15 [1,3,0,11,0,14,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100442
  decide +kernel

theorem step80069 : Forces 17 181 15 [1,3,0,11,0,0,6,14,9,12,10,0,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x861398b1ac50c6249a2394834518828c2),(1,p 0x42d98c58c62889e294824418820c2),(1,p 0x318c1a294a)] ?_
  decide +kernel

theorem step80070 : Forces 17 181 15 [1,3,0,11,0,0,6,0,9,12,10,14,0,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b073565ca41c99e39482c518828c2),(370,p 0x84e6b06b565ca41c99e39482c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step80071 : Forces 17 181 15 [1,3,0,11,0,0,6,0,9,12,10,0,14,8,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step63890 : Forces 17 181 14 [1,3,0,11,0,0,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80066⟩, True.intro⟩, step80067⟩, step80068⟩, True.intro⟩, step80069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80070⟩, step80071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41918 : Forces 17 181 13 [1,3,0,11,0,0,6,0,9,12,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63890
  decide +kernel

theorem step80072 : Forces 17 181 15 [1,3,0,11,0,0,6,0,9,0,10,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41caa6394834618830c2),(4,p 0x42835841ab3662925cb41caa2394834618830c2),(12,p 0x42835839ab3662925ca41c9a2394834518828c2),(8,p 0x2135ac325a9254941c89e294824418820c2),(4,p 0xd6b4b94a49121071e314a1c318818c2),(2,p 0xd6b4529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step80073 : Forces 17 181 15 [1,3,14,11,0,0,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 10000 [(952,p 0x2141ac1cd59931492a520e4cf1ca40a51852882942),(477,p 0x35ad2e52924c941c7962948),(476,p 0x529421081a294a),(476,p 0xa528318c),(476,p 0x318c)] ?_
  decide +kernel

theorem step80074 : Forces 17 181 15 [1,3,0,11,14,0,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 10004 [(205,p 0x2141ac20d59d354932620e54931441883c718838c2),(41,p 0x2141ac20d59b314932620e54931441883c718838c2),(492,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(164,p 0x2141ac1ad59931492a520e44731439882c518828c2),(409,p 0xa52818c6)] ?_
  decide +kernel

theorem step126558 : Forces 17 181 17 [1,3,0,11,0,14,6,0,9,0,10,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step126559 : Forces 17 181 17 [1,3,16,11,0,14,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step126560 : Forces 17 181 17 [1,3,0,11,16,14,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 42 [(1,p 0x10a0d6106ace9aa49931071683094144a083c718838c2),(3,p 0x42835835ab32629254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step126561 : Forces 17 181 17 [1,3,0,11,0,14,6,16,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step153990 : Forces 17 181 18 [1,3,0,11,0,14,6,0,9,16,10,12,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step153991 : Forces 17 181 18 [1,3,17,11,0,14,6,0,9,16,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step153992 : Forces 17 181 18 [1,3,0,11,17,14,6,0,9,16,10,12,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b0835639aa1ad499310714830941442083c718838c2),(416,p 0x8506b06b5654a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step153993 : Forces 17 181 18 [1,3,0,11,0,14,6,17,9,16,10,12,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step153994 : Forces 17 181 18 [1,3,0,11,0,14,6,0,9,16,10,12,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step126562 : Forces 17 181 17 [1,3,0,11,0,14,6,0,9,16,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step153990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153991⟩, True.intro⟩, step153992⟩, True.intro⟩, True.intro⟩, step153993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126563 : Forces 17 181 17 [1,3,0,11,0,14,6,0,9,0,10,12,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step100443 : Forces 17 181 16 [1,3,0,11,0,14,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step126558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126559⟩, True.intro⟩, step126560⟩, True.intro⟩, True.intro⟩, step126561⟩, True.intro⟩, step126562⟩, True.intro⟩, True.intro⟩, step126563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80075 : Forces 17 181 15 [1,3,0,11,0,14,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100443
  decide +kernel

theorem step80076 : Forces 17 181 15 [1,3,0,11,0,0,6,14,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x2141ac1cd599314916a40b51c9a239482c518828c2),(477,p 0x6b5a294a1a294a1c318818c2)] ?_
  decide +kernel

theorem step80077 : Forces 17 181 15 [1,3,0,11,0,0,6,0,9,14,10,12,0,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b073565ca41c99e39482c518828c2),(370,p 0x84e6b06b565ca41c99e39482c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step80078 : Forces 17 181 15 [1,3,0,11,0,0,6,0,9,0,10,12,14,8,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step63891 : Forces 17 181 14 [1,3,0,11,0,0,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step80072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80073⟩, True.intro⟩, step80074⟩, step80075⟩, True.intro⟩, step80076⟩, True.intro⟩, step80077⟩, True.intro⟩, True.intro⟩, step80078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41919 : Forces 17 181 13 [1,3,0,11,0,0,6,0,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63891
  decide +kernel

theorem step41920 : Forces 17 181 13 [1,3,0,11,0,0,6,0,9,0,10,0,12,8,5,2] [] Required := by
  refine priced 10000 [(204,p 0x21418b3a6a925cb41caa641483c718838c2),(379,p 0x21418b3662925cb41c9a2394834518828c2),(437,p 0x1b318b325a9254941c89e294824418820c2),(88,p 0x1b318b2e5a924c941c79e294824418820c2)] ?_
  decide +kernel

theorem step21825 : Forces 17 181 12 [1,3,0,11,0,0,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41914⟩, True.intro⟩, step41915⟩, step41916⟩, True.intro⟩, step41917⟩, True.intro⟩, step41918⟩, True.intro⟩, step41919⟩, step41920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
