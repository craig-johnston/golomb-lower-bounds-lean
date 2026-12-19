import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21877 : Forces 17 181 12 [1,3,0,0,0,0,6,0,10,9,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4c9683954cf34618830c2),(4,p 0x10c309ab50c5a4b96839544f34618830c2),(12,p 0x10c2e9ab50c5a4b94839344f34518828c2),(8,p 0x10b6c98b50b5a4a9283913cb24418820c2),(4,p 0x6d964b5a8890838f3491c318818c2),(2,p 0x6d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step21878 : Forces 17 181 12 [1,3,11,0,0,0,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step21879 : Forces 17 181 12 [1,3,0,11,0,0,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x8616cc5a862d25ca41c99e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step42041 : Forces 17 181 13 [1,3,0,0,11,0,6,0,10,9,0,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step42042 : Forces 17 181 13 [1,3,12,0,11,0,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42043 : Forces 17 181 13 [1,3,0,12,11,0,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(208,p 0x430ba6ad431692e5a0e4c8314398834518828c2),(417,p 0x430ba6ad431692e520e4c8314398834518828c2),(208,p 0x430b662d431692e520e4c831439882c518828c2),(209,p 0x42eb262d431692a520e44731439882c518828c2),(416,p 0xb5ac318c)] ?_
  decide +kernel

theorem step42044 : Forces 17 181 13 [1,3,0,0,11,12,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(249,p 0x430c282d43969325a0e2d061482933c718838c2),(166,p 0x430ba6ad431692e520e250610828f34518828c2),(290,p 0x430b662d431692e520e250610828f2c518828c2),(42,p 0x10b6c96b50b5a4992838b1c318818c2),(83,p 0x10b2c96b50b5a4990838b1c318818c2),(539,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step42045 : Forces 17 181 13 [1,3,0,0,11,0,6,12,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(91,p 0x430c282d4356918b40c59cb9462933c618830c2),(91,p 0x2185d356a18b48b5a0a92628f34518828c2),(273,p 0x2185d356a18b48b5a0990628f34518828c2),(90,p 0x2185b316a18b48b5a0990628f2c518828c2),(728,p 0x10b6c98b50b5a488e628b24418820c2),(545,p 0x6318)] ?_
  decide +kernel

theorem step80205 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,9,12,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step80206 : Forces 17 181 15 [1,3,14,0,11,0,6,0,10,9,12,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step80207 : Forces 17 181 15 [1,3,0,14,11,0,6,0,10,9,12,0,0,8,5,2] [] Required := by
  refine priced 102 [(2,p 0x2185062c83143589325a0e5ca31441883c718838c2),(3,p 0x2184d62c631431892e520e4c831439882c518828c2),(3,p 0x2184d62c631431892e520e44731439882c518828c2),(2,p 0x10ba6b16318a2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step80208 : Forces 17 181 15 [1,3,0,0,11,14,6,0,10,9,12,0,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step80209 : Forces 17 181 15 [1,3,0,0,11,0,6,14,10,9,12,0,0,8,5,2] [] Required := by
  refine priced 10001 [(455,p 0x861398b1ac50c624a92628f34518828c2),(454,p 0x861398b18c50c624990628f2c518828c2),(455,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step80210 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,9,12,14,0,8,5,2] [] Required := by
  refine priced 10002 [(306,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(183,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(245,p 0x8506b06b565ca41c88e628f2c518828c2),(275,p 0x6b5a21080c63091c318818c2),(245,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step80211 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,9,12,0,14,8,5,2] [] Required := by
  refine priced 10003 [(435,p 0x10a0c58e62863125cb41c990628f2c518828c2),(507,p 0x3663164c941c78e628b24418820c2),(145,p 0x3663164c941c78e628b1c318818c2),(217,p 0x3663164c841c78e628b1c318818c2),(653,p 0x3263164c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step63910 : Forces 17 181 14 [1,3,0,0,11,0,6,0,10,9,12,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80206⟩, step80207⟩, True.intro⟩, step80208⟩, True.intro⟩, step80209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80210⟩, step80211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42046 : Forces 17 181 13 [1,3,0,0,11,0,6,0,10,9,12,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63910
  decide +kernel

theorem step80212 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,9,0,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step80213 : Forces 17 181 15 [1,3,14,0,11,0,6,0,10,9,0,12,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac3662d431692a520e4c831478a41852082902),(714,p 0x2141ac3662d431692a520e44731468a41852082902),(358,p 0x35ad16b588420318c),(1428,p 0x16b588420318c),(714,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80214 : Forces 17 181 15 [1,3,0,14,11,0,6,0,10,9,0,12,0,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731439882c518828c2),(741,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80215 : Forces 17 181 15 [1,3,0,0,11,14,6,0,10,9,0,12,0,8,5,2] [] Required := by
  refine priced 9996 [(185,p 0x2141ac4282d4416932620e2d061482913c718838c2),(648,p 0x2141ac3662d431692a520e250610828f2c518828c2),(371,p 0x6b5a64b5a889083891c318818c2),(92,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step80216 : Forces 17 181 15 [1,3,0,0,11,0,6,14,10,9,0,12,0,8,5,2] [] Required := by
  refine priced 9999 [(238,p 0x2141ac426ad4316916b40b59ca92628f2c518828c2),(714,p 0x2141ac3662d4316916b40b59c990628f2c518828c2),(238,p 0x1ad68b5ac78c62891c318818c2),(239,p 0x6b5a2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step126648 : Forces 17 181 17 [1,3,0,0,11,0,6,0,10,9,14,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step126649 : Forces 17 181 17 [1,3,16,0,11,0,6,0,10,9,14,12,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step126650 : Forces 17 181 17 [1,3,0,16,11,0,6,0,10,9,14,12,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x10a0d6106ac835439a932620e5ca31449883c718838c2),(2,p 0x42835835ab2e520e4c731439882c518828c2),(1,p 0x427b5835ab2a520e44731439882c518828c2),(1,p 0x42735835ab2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step126651 : Forces 17 181 17 [1,3,0,0,11,16,6,0,10,9,14,12,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step126652 : Forces 17 181 17 [1,3,0,0,11,0,6,16,10,9,14,12,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step126653 : Forces 17 181 17 [1,3,0,0,11,0,6,0,10,9,14,12,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step100458 : Forces 17 181 16 [1,3,0,0,11,0,6,0,10,9,14,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step126648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126649⟩, step126650⟩, True.intro⟩, step126651⟩, True.intro⟩, step126652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80217 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,9,14,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100458
  decide +kernel

theorem step80218 : Forces 17 181 15 [1,3,0,0,11,0,6,0,10,9,0,12,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step63911 : Forces 17 181 14 [1,3,0,0,11,0,6,0,10,9,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step80212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80213⟩, step80214⟩, True.intro⟩, step80215⟩, True.intro⟩, step80216⟩, True.intro⟩, True.intro⟩, step80217⟩, True.intro⟩, step80218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42047 : Forces 17 181 13 [1,3,0,0,11,0,6,0,10,9,0,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63911
  decide +kernel

theorem step42048 : Forces 17 181 13 [1,3,0,0,11,0,6,0,10,9,0,0,12,8,5,2] [] Required := by
  refine priced 10004 [(824,p 0x2174d5a862d25ca41c990628f34518828c2),(117,p 0x1b64b5a85ad24c941c78e628b1c318818c2),(118,p 0x1964b5a85ad24c941c78e628b1c318818c2),(117,p 0x195cb5a85ad24c941c78c628b1c318818c2),(118,p 0xcae5ad444841c78c62891c318818c2),(118,p 0x325ad621080c63091c318818c2),(117,p 0x5ad6)] ?_
  decide +kernel

theorem step21880 : Forces 17 181 12 [1,3,0,0,11,0,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42042⟩, step42043⟩, True.intro⟩, step42044⟩, True.intro⟩, step42045⟩, True.intro⟩, True.intro⟩, step42046⟩, step42047⟩, step42048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21881 : Forces 17 181 12 [1,3,0,0,0,11,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 73 [(1,p 0x8618505a872d264c41c5a0c5533c718838c2),(1,p 0x8618505a872d264c41c5a0c5513c718838c2),(1,p 0x8616cc5a862d254a41c4a0c44f2c518828c2),(4,p 0x85d64c5a85ad254941c420c3cd24418820c2),(3,p 0x1b64b5ac42102c91c318818c2),(1,p 0x1b64b5ac59218c6)] ?_
  decide +kernel

theorem step21882 : Forces 17 181 12 [1,3,0,0,0,0,6,11,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 34 [(1,p 0x86184d5a862d2316816b3954cf34618830c2),(1,p 0x430ba6ad4316916b41344f34518828c2),(2,p 0x216d9316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step21883 : Forces 17 181 12 [1,3,0,0,0,0,6,0,10,9,11,0,0,8,5,2] [] Required := by
  refine priced 1000000 [(32258,p 0x861418b20c50e624c9883975513c718838c2),(10753,p 0x85d358b18c50c624b9483913cf2c518828c2),(53763,p 0x42d98c58c628a92838f3cb24418820c2),(14337,p 0x42d98c58c628992838f3cb24418820c2),(3584,p 0x1b64c62c890838f2c91c318818c2)] ?_
  decide +kernel

theorem step42049 : Forces 17 181 13 [1,3,0,0,0,0,6,0,10,9,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step42050 : Forces 17 181 13 [1,3,12,0,0,0,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42051 : Forces 17 181 13 [1,3,0,12,0,0,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(128,p 0x4283588505a872d264c41cba641483c718838c2),(769,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(129,p 0x42735864c5a862d254941c89e314824418820c2),(128,p 0x325ad421081e294a1c318818c2)] ?_
  decide +kernel

theorem step80219 : Forces 17 181 15 [1,3,0,0,12,0,6,0,10,9,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step80220 : Forces 17 181 15 [1,3,14,0,12,0,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac3662d431692a520e4c831478a41852082902),(714,p 0x2141ac3662d431692a520e44731468a41852082902),(358,p 0x35ad16b588420318c),(1428,p 0x16b588420318c),(714,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80221 : Forces 17 181 15 [1,3,0,14,12,0,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731439882c518828c2),(741,p 0xb5ac318c)] ?_
  decide +kernel

theorem step80222 : Forces 17 181 15 [1,3,0,0,12,14,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine priced 9996 [(185,p 0x2141ac4282d4416932620e2d061482913c718838c2),(648,p 0x2141ac3662d431692a520e250610828f2c518828c2),(371,p 0x6b5a64b5a889083891c318818c2),(92,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step80223 : Forces 17 181 15 [1,3,0,0,12,0,6,14,10,9,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(238,p 0x2141ac426ad4316916b40b59ca92628f2c518828c2),(714,p 0x2141ac3662d4316916b40b59c990628f2c518828c2),(238,p 0x1ad68b5ac78c62891c318818c2),(239,p 0x6b5a2d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step80224 : Forces 17 181 15 [1,3,0,0,12,0,6,0,10,9,14,11,0,8,5,2] [] Required := by
  refine priced 10002 [(306,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(183,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(245,p 0x8506b06b565ca41c88e628f2c518828c2),(275,p 0x6b5a21080c63091c318818c2),(245,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step80225 : Forces 17 181 15 [1,3,0,0,12,0,6,0,10,9,0,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step63912 : Forces 17 181 14 [1,3,0,0,12,0,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step80219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80220⟩, step80221⟩, True.intro⟩, step80222⟩, True.intro⟩, step80223⟩, True.intro⟩, True.intro⟩, step80224⟩, True.intro⟩, step80225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42052 : Forces 17 181 13 [1,3,0,0,12,0,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63912
  decide +kernel

theorem step42053 : Forces 17 181 13 [1,3,0,0,0,12,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(106,p 0x4283588505a872d264c41c5a0c5513c718838c2),(52,p 0x4283588505a86ad264c41c5a0c5513c718838c2),(106,p 0x4283588505a86ad264c41c5a0c4d13c718838c2),(158,p 0x4283586cc5a862d254a41c4a0c44f2c518828c2),(422,p 0x4283586cc5a862d254a41c4a0c3cf2c418820c2),(185,p 0x1ad68b5ac42102c91c318818c2),(369,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step42054 : Forces 17 181 13 [1,3,0,0,0,0,6,12,10,9,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(143,p 0x42835874d5a862d2316818b3954cf34518828c2),(128,p 0x42835874d5a862d2316818b3954cf2c518828c2),(86,p 0x2141ac3a6ad4316916b4154cf2c518828c2),(57,p 0x2141ac3a6ad4316916b41344f2c518828c2),(356,p 0x2141ac3662d4316916b41344f2c518828c2),(15,p 0x10a0d61b316a16b49344b24418820c2),(370,p 0x109ad619316a16b4913cb24418820c2),(15,p 0x109ad619316a16b4913cb24318818c2),(185,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step42055 : Forces 17 181 13 [1,3,0,0,0,0,6,0,10,9,12,11,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x42835841ab20d50e6a4c9883974d13c718838c2),(513,p 0x10a0d60e6acb9483933cf2c518828c2),(257,p 0xd6b4990838f2c91c318818c2),(256,p 0x10840f2c91c318818c2)] ?_
  decide +kernel

theorem step42056 : Forces 17 181 13 [1,3,0,0,0,0,6,0,10,9,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4c9683954cf34618830c2),(4,p 0x109ab50c5a4b96839544f34618830c2),(12,p 0xe9ab50c5a4b94839344f34518828c2),(8,p 0xc98b50b5a4a9283913cb24418820c2),(4,p 0x64b5a8890838f3491c318818c2),(2,p 0x2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step21884 : Forces 17 181 12 [1,3,0,0,0,0,6,0,10,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42050⟩, step42051⟩, step42052⟩, step42053⟩, True.intro⟩, step42054⟩, True.intro⟩, True.intro⟩, step42055⟩, True.intro⟩, step42056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21885 : Forces 17 181 12 [1,3,0,0,0,0,6,0,10,9,0,0,11,8,5,2] [] Required := by
  refine collision 8 10 12 14 19 ?_
  decide +kernel

theorem step8999 : Forces 17 181 11 [1,3,0,0,0,0,6,0,10,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21878⟩, step21879⟩, step21880⟩, step21881⟩, True.intro⟩, step21882⟩, True.intro⟩, True.intro⟩, step21883⟩, step21884⟩, step21885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21886 : Forces 17 181 12 [1,3,0,0,0,0,6,0,0,9,10,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c9683954cf34618830c2),(4,p 0x10c28316358a32b96839544f34618830c2),(12,p 0x10c27316358a32b94839344f34518828c2),(8,p 0x10b66316318a2ea9283913cb24418820c2),(4,p 0x6d9318b2a890838f3491c318818c2),(2,p 0x6cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step21887 : Forces 17 181 12 [1,3,11,0,0,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step42057 : Forces 17 181 13 [1,3,0,11,0,0,6,0,0,9,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step42058 : Forces 17 181 13 [1,3,12,11,0,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42059 : Forces 17 181 13 [1,3,0,11,12,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(267,p 0x430a0c590628db25a0e54931441883c718838c2),(133,p 0x4309cc58d628cae5a0e4c831439882c518828c2),(267,p 0x42f9ac58c628cae520e44831439882c518828c2),(266,p 0x42e9ac58c628bae520e44731439882c518828c2)] ?_
  decide +kernel

theorem step42060 : Forces 17 181 13 [1,3,0,11,0,12,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x430a0c590628db2620e2d062641483c718838c2),(167,p 0x42d98c58c628baa4a0e21061e314824418820c2),(500,p 0x42d98c58c628ba64a0e21061e314824418820c2),(167,p 0x42d98c58c628ba64a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step80226 : Forces 17 181 15 [1,3,0,11,0,0,6,12,0,9,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step80227 : Forces 17 181 15 [1,3,14,11,0,0,6,12,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step80228 : Forces 17 181 15 [1,3,0,11,14,0,6,12,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 61 [(1,p 0x2185062c831464c4a0624e54931441883c718838c2),(1,p 0x2184e62c6b1464b4a05a4e4c8314398834518828c2),(1,p 0x2184d62c631464b4a0524e4c831439882c518828c2),(1,p 0x2184d62c631464b4a0524e44831439882c518828c2),(2,p 0x217cd62c63145cb4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step80229 : Forces 17 181 15 [1,3,0,11,0,14,6,12,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x2185062c831464c4a0624e2d262641483c718838c2),(371,p 0x10ba6316318a2e525025271e314824418820c2),(185,p 0x10b66316318a2e525025271e294824418820c2),(185,p 0x10b66316318a2a4a5025271e294824418820c2)] ?_
  decide +kernel

theorem step80230 : Forces 17 181 15 [1,3,0,11,0,0,6,12,14,9,10,0,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x861398b1ac50c6249a2394834518828c2),(1,p 0x42d98c58c62889e294824418820c2),(1,p 0x318c1a294a)] ?_
  decide +kernel

theorem step80231 : Forces 17 181 15 [1,3,0,11,0,0,6,12,0,9,10,14,0,8,5,2] [] Required := by
  refine priced 9999 [(139,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(139,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(555,p 0x2141ac1cd58d6a8c96940a49c9a239482c518828c2),(556,p 0x25291e294a1c318818c2)] ?_
  decide +kernel

theorem step80232 : Forces 17 181 15 [1,3,0,11,0,0,6,12,0,9,10,0,14,8,5,2] [] Required := by
  refine priced 10002 [(549,p 0x10a0c58d628b96940b49c9a239482c518828c2),(84,p 0x109ac58c628b94940a49c8a239482c518828c2),(591,p 0xd98c58c628b94940949c89e294824418820c2),(126,p 0x3663165494a089a294824418820c2),(928,p 0x1a294a)] ?_
  decide +kernel

theorem step63913 : Forces 17 181 14 [1,3,0,11,0,0,6,12,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80227⟩, True.intro⟩, step80228⟩, step80229⟩, True.intro⟩, True.intro⟩, step80230⟩, True.intro⟩, True.intro⟩, step80231⟩, step80232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42061 : Forces 17 181 13 [1,3,0,11,0,0,6,12,0,9,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63913
  decide +kernel

theorem step80233 : Forces 17 181 15 [1,3,0,11,0,0,6,0,12,9,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step80234 : Forces 17 181 15 [1,3,14,11,0,0,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step80235 : Forces 17 181 15 [1,3,0,11,14,0,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(234,p 0x2185062c8314398932620e5ca31441883c718838c2),(58,p 0x2184e62c6b1431892e5a0e4c831439882c518828c2),(351,p 0x217cd62c631431892e520e44731439882c518828c2),(468,p 0x10b66316318a2a4a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step80236 : Forces 17 181 15 [1,3,0,11,0,14,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(324,p 0x2185062c8314358932620e2d062641483c718838c2),(32,p 0x2185062c731431892e520e25061e39482c518828c2),(162,p 0x10b66316318a2a4a0e21061e314824418820c2),(485,p 0x10b66316318a264a0e21061e314824418820c2),(162,p 0x10b66316318a264a0e21061e294824418820c2),(162,p 0x6318)] ?_
  decide +kernel

theorem step80237 : Forces 17 181 15 [1,3,0,11,0,0,6,14,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x861398b1ac50c6249a2394834518828c2),(1,p 0x42d98c58c62889e294824418820c2),(1,p 0x318c1a294a)] ?_
  decide +kernel

theorem step80238 : Forces 17 181 15 [1,3,0,11,0,0,6,0,12,9,10,14,0,8,5,2] [] Required := by
  refine priced 10003 [(282,p 0x2141ac20d5906a86b5264c41cba641483c718838c2),(422,p 0x8506b073565ca41c99e39482c518828c2),(141,p 0x426b5854941c89e294824418820c2),(282,p 0x6b5a44841c796294824318818c2)] ?_
  decide +kernel

theorem step80239 : Forces 17 181 15 [1,3,0,11,0,0,6,0,12,9,10,0,14,8,5,2] [] Required := by
  refine priced 10002 [(131,p 0x10a0c58e62863125ca41c9a239482c518828c2),(523,p 0x109cc58c62863125ca41c9a239482c518828c2),(130,p 0x109cc58c62863125ca41c99e39482c518828c2),(164,p 0x6cc62c631454941c89e314824418820c2),(163,p 0x3663164c941c79e314824418820c2),(164,p 0x3663164c941c79e294824418820c2)] ?_
  decide +kernel

theorem step63914 : Forces 17 181 14 [1,3,0,11,0,0,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80234⟩, True.intro⟩, step80235⟩, step80236⟩, True.intro⟩, step80237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80238⟩, step80239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42062 : Forces 17 181 13 [1,3,0,11,0,0,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63914
  decide +kernel

theorem step42063 : Forces 17 181 13 [1,3,0,11,0,0,6,0,0,9,10,12,0,8,5,2] [] Required := by
  refine priced 41 [(1,p 0x42835841ab20d51b64c41cba641483c718838c2),(2,p 0x42835839ab1ad5195ca41c9a239482c518828c2),(1,p 0x1ad69544841c796294824318818c2),(1,p 0x6b5a55121071e294a24318818c2)] ?_
  decide +kernel

theorem step42064 : Forces 17 181 13 [1,3,0,11,0,0,6,0,0,9,10,0,12,8,5,2] [] Required := by
  refine priced 10000 [(513,p 0x21418b1cc5195cb41c9a239482c518828c2),(256,p 0x1d358b18c51754941c89e314824418820c2),(1026,p 0x18c61544841c79a29481c318818c2),(256,p 0x18c61544841c79629481c318818c2),(257,p 0x4c8420318c)] ?_
  decide +kernel

theorem step21888 : Forces 17 181 12 [1,3,0,11,0,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42058⟩, True.intro⟩, step42059⟩, step42060⟩, True.intro⟩, step42061⟩, step42062⟩, True.intro⟩, True.intro⟩, step42063⟩, step42064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42065 : Forces 17 181 13 [1,3,0,0,11,0,6,0,0,9,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step42066 : Forces 17 181 13 [1,3,12,0,11,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step42067 : Forces 17 181 13 [1,3,0,12,11,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(267,p 0x430a0c590628db25a0e54931441883c718838c2),(133,p 0x4309cc58d628cae5a0e4c831439882c518828c2),(267,p 0x42f9ac58c628cae520e44831439882c518828c2),(266,p 0x42e9ac58c628bae520e44731439882c518828c2)] ?_
  decide +kernel

theorem step42068 : Forces 17 181 13 [1,3,0,0,11,12,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 9997 [(282,p 0x430a0c590628db2620e2d061682933c718838c2),(198,p 0x430a0c590628cae5a0e29061282913c718838c2),(28,p 0x10b663165d1210710830b1c318818c2),(226,p 0x85b318b2e890838b1c318818c2),(29,p 0x859318b2a890838b1c318818c2),(310,p 0x1b318c2a890838b1c318818c2),(29,p 0x1b318c26890838b1c318818c2),(310,p 0x6cc63099084091c318818c2)] ?_
  decide +kernel

theorem step42069 : Forces 17 181 13 [1,3,0,0,11,0,6,12,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(135,p 0x430a0c590628c98940c49cb9462913c718838c2),(406,p 0x4309cc58d628c96940b49c990628f2c518828c2),(45,p 0x4309cc58c628c96940b49c990628f2c518828c2),(90,p 0x4309ac58c628b96940a49c990628f2c518828c2),(180,p 0x4309ac58c628b96940a49c890628f2c518828c2),(495,p 0x36631825290e63091c318818c2)] ?_
  decide +kernel

theorem step80240 : Forces 17 181 15 [1,3,0,0,11,0,6,0,12,9,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step80241 : Forces 17 181 15 [1,3,14,0,11,0,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step126654 : Forces 17 181 17 [1,3,0,14,11,0,6,0,12,9,10,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step126655 : Forces 17 181 17 [1,3,16,14,11,0,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step126656 : Forces 17 181 17 [1,3,0,14,11,16,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a1cc499310716830a4144a083c718838c2),(371,p 0x10b66316318a264a0e24418820c2),(370,p 0x10b26316318a264a0e24418820c2)] ?_
  decide +kernel

theorem step126657 : Forces 17 181 17 [1,3,0,14,11,0,6,16,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 4999 [(345,p 0x4309cc58d62863124c8314398834518828c2),(172,p 0x42e9ac58c62863124c831439882c518828c2)] ?_
  decide +kernel

theorem step126658 : Forces 17 181 17 [1,3,0,14,11,0,6,0,12,9,10,16,0,8,5,2] [] Required := by
  refine priced 9999 [(222,p 0x10a0d6106ac835435a932620e54931441883c718838c2),(667,p 0x42835835ab2e520e44831439882c518828c2),(222,p 0x1ad69121071e318a1c318818c2)] ?_
  decide +kernel

theorem step126659 : Forces 17 181 17 [1,3,0,14,11,0,6,0,12,9,10,0,16,8,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step100459 : Forces 17 181 16 [1,3,0,14,11,0,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step126654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126655⟩, True.intro⟩, True.intro⟩, step126656⟩, True.intro⟩, step126657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126658⟩, step126659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80242 : Forces 17 181 15 [1,3,0,14,11,0,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100459
  decide +kernel

theorem step80243 : Forces 17 181 15 [1,3,0,0,11,14,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step80244 : Forces 17 181 15 [1,3,0,0,11,0,6,14,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(455,p 0x861398b1ac50c624a92628f34518828c2),(454,p 0x861398b18c50c624990628f2c518828c2),(455,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step80245 : Forces 17 181 15 [1,3,0,0,11,0,6,0,12,9,10,14,0,8,5,2] [] Required := by
  refine priced 9997 [(288,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(97,p 0x10a0d60e6ac6b545cb41c990628f2c518828c2),(384,p 0x8506b06b565ca41c890628f2c518828c2),(289,p 0x1ad69121070e63091c318818c2),(480,p 0x18c6)] ?_
  decide +kernel

theorem step80246 : Forces 17 181 15 [1,3,0,0,11,0,6,0,12,9,10,0,14,8,5,2] [] Required := by
  refine priced 10003 [(435,p 0x10a0c58e62863125cb41c990628f2c518828c2),(507,p 0x3663164c941c78e628b24418820c2),(145,p 0x3663164c941c78e628b1c318818c2),(217,p 0x3663164c841c78e628b1c318818c2),(653,p 0x3263164c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step63915 : Forces 17 181 14 [1,3,0,0,11,0,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80241⟩, step80242⟩, True.intro⟩, step80243⟩, True.intro⟩, step80244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80245⟩, step80246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42070 : Forces 17 181 13 [1,3,0,0,11,0,6,0,12,9,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63915
  decide +kernel

theorem step42071 : Forces 17 181 13 [1,3,0,0,11,0,6,0,0,9,10,12,0,8,5,2] [] Required := by
  refine priced 10003 [(67,p 0x42835841ab20d51b64c41cb9462913c718838c2),(333,p 0x42835841ab20d51b64c41ca9262913c718838c2),(267,p 0x2141ac1cd5995ca41c890628f2c518828c2),(533,p 0x6b5a55121070c63091c318818c2)] ?_
  decide +kernel

theorem step42072 : Forces 17 181 13 [1,3,0,0,11,0,6,0,0,9,10,0,12,8,5,2] [] Required := by
  refine priced 9999 [(294,p 0x21398b1ac5195ca41c990628f34518828c2),(588,p 0x21398b1ac5175ca41c990628f2c518828c2),(294,p 0xc98c59544841c78c628b1c318818c2),(295,p 0x18c61544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step21889 : Forces 17 181 12 [1,3,0,0,11,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42066⟩, step42067⟩, True.intro⟩, step42068⟩, True.intro⟩, step42069⟩, step42070⟩, True.intro⟩, True.intro⟩, step42071⟩, step42072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21890 : Forces 17 181 12 [1,3,0,0,0,11,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c51b64c41c5a0c5513c718838c2),(186,p 0x85b318b18c51754941c420c3cb24418820c2),(555,p 0x85b318b18c5174c841c420c3cb24418820c2)] ?_
  decide +kernel

theorem step21891 : Forces 17 181 12 [1,3,0,0,0,0,6,11,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(128,p 0x861418b20c51931281893974d13c718838c2),(21,p 0x861418b1ac5192d2816939545134518828c2),(448,p 0x861398b1ac5192d2816939344f2c518828c2),(235,p 0x861358b18c5172d2814939344f2c518828c2),(21,p 0x85b318b18c51729281293913cb24418820c2),(533,p 0x1b318c12948f2c91c318818c2)] ?_
  decide +kernel

theorem step21892 : Forces 17 181 12 [1,3,0,0,0,0,6,0,11,9,10,0,0,8,5,2] [] Required := by
  refine priced 1000000 [(32258,p 0x861418b20c50e624c9883975513c718838c2),(10753,p 0x85d358b18c50c624b9483913cf2c518828c2),(53763,p 0x42d98c58c628a92838f3cb24418820c2),(14337,p 0x42d98c58c628992838f3cb24418820c2),(3584,p 0x1b64c62c890838f2c91c318818c2)] ?_
  decide +kernel

theorem step21893 : Forces 17 181 12 [1,3,0,0,0,0,6,0,0,9,10,11,0,8,5,2] [] Required := by
  refine priced 10006 [(265,p 0x8506b0835641aa3ac9883974d13c718838c2),(105,p 0x8506b07b5635aa32b96839344f2c518828c2),(318,p 0x8506b0735635aa32b94839144f2c518828c2),(264,p 0x35ad2a890838f2cb1c318818c2),(212,p 0x35ad2a890838f2c91c318818c2),(265,p 0x26890838f2c91c318818c2)] ?_
  decide +kernel

theorem step21894 : Forces 17 181 12 [1,3,0,0,0,0,6,0,0,9,10,0,11,8,5,2] [] Required := by
  refine collision 9 11 12 14 19 ?_
  decide +kernel

theorem step9000 : Forces 17 181 11 [1,3,0,0,0,0,6,0,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21887⟩, step21888⟩, step21889⟩, step21890⟩, True.intro⟩, step21891⟩, step21892⟩, True.intro⟩, True.intro⟩, step21893⟩, step21894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
