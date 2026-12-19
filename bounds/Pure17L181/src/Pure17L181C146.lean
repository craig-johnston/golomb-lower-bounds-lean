import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75130 : Forces 17 181 15 [1,3,0,0,0,0,7,0,9,12,10,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step75131 : Forces 17 181 15 [1,3,14,0,0,0,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step75132 : Forces 17 181 15 [1,3,0,14,0,0,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x4309cc58c62863125ca41c99e39482c518828c2),(666,p 0x216cc62c631454941c89e294824418820c2),(667,p 0x318c1a294a),(667,p 0x1a294a)] ?_
  decide +kernel

theorem step94108 : Forces 17 181 16 [1,3,0,0,14,0,7,0,9,12,10,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step94109 : Forces 17 181 16 [1,3,15,0,14,0,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x10b66316318a264a0e3c731458841842082102),(833,p 0x759318b26420e3c63142108),(833,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step118766 : Forces 17 181 17 [1,3,0,15,14,0,7,0,9,12,10,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step118767 : Forces 17 181 17 [1,3,16,15,14,0,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step149423 : Forces 17 181 18 [1,3,0,15,14,16,7,0,9,12,10,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149424 : Forces 17 181 18 [1,3,17,15,14,16,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step149425 : Forces 17 181 18 [1,3,0,15,14,16,7,17,9,12,10,0,0,5,6,2] [] Required := by
  refine collision 3 6 6 10 45 ?_
  decide +kernel

theorem step170202 : Forces 17 181 19 [1,3,0,15,14,16,7,0,9,12,10,17,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170203 : Forces 17 181 19 [1,3,18,15,14,16,7,0,9,12,10,17,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step170204 : Forces 17 181 19 [1,3,0,15,14,16,7,18,9,12,10,17,0,5,6,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step170205 : Forces 17 181 19 [1,3,0,15,14,16,7,0,9,12,10,17,18,5,6,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step149426 : Forces 17 181 18 [1,3,0,15,14,16,7,0,9,12,10,17,0,5,6,2] [] Required := by
  refine splitGap ?_ step170202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149427 : Forces 17 181 18 [1,3,0,15,14,16,7,0,9,12,10,0,17,5,6,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step118768 : Forces 17 181 17 [1,3,0,15,14,16,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149426⟩, step149427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118769 : Forces 17 181 17 [1,3,0,15,14,0,7,16,9,12,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x4309cc58c62863124c831439882c518828c2),(666,p 0x10b66316318a22398a24418820c2),(667,p 0xc630318c)] ?_
  decide +kernel

theorem step118770 : Forces 17 181 17 [1,3,0,15,14,0,7,0,9,12,10,16,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x42835839ab2e5a0e4c831439882c518828c2),(1,p 0x42835839ab2e520e4c731439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step118771 : Forces 17 181 17 [1,3,0,15,14,0,7,0,9,12,10,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step94110 : Forces 17 181 16 [1,3,0,15,14,0,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118767⟩, True.intro⟩, True.intro⟩, step118768⟩, True.intro⟩, step118769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118770⟩, step118771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94111 : Forces 17 181 16 [1,3,0,0,14,15,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step94112 : Forces 17 181 16 [1,3,0,0,14,0,7,15,9,12,10,0,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step94113 : Forces 17 181 16 [1,3,0,0,14,0,7,0,9,12,10,15,0,5,6,2] [] Required := by
  refine priced 10003 [(164,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(328,p 0x8506b073565cb41c990628f2c518828c2),(328,p 0x8506b073565ca41c98e628f2c518828c2),(491,p 0x6b5a21080e63091c318818c2),(164,p 0x18c61218c6)] ?_
  decide +kernel

theorem step94114 : Forces 17 181 16 [1,3,0,0,14,0,7,0,9,12,10,0,15,5,6,2] [] Required := by
  refine priced 10002 [(690,p 0x109cc58d62863125ca41c990628f34518828c2),(689,p 0x3663164c941c78e628b1c318818c2),(345,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step75133 : Forces 17 181 15 [1,3,0,0,14,0,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94109⟩, step94110⟩, True.intro⟩, step94111⟩, True.intro⟩, step94112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94113⟩, step94114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75134 : Forces 17 181 15 [1,3,0,0,0,14,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step75135 : Forces 17 181 15 [1,3,0,0,0,0,7,14,9,12,10,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step75136 : Forces 17 181 15 [1,3,0,0,0,0,7,0,9,12,10,14,0,5,6,2] [] Required := by
  refine priced 9996 [(179,p 0x42835841ab20d50e6a4c9883974d13c718838c2),(404,p 0x10a0d60e6acb96839344f2c518828c2),(224,p 0x10a0d60e6acb9483933cf2c518828c2),(493,p 0x35ad10840f2c91c318818c2),(180,p 0x1a59218c6)] ?_
  decide +kernel

theorem step75137 : Forces 17 181 15 [1,3,0,0,0,0,7,0,9,12,10,0,14,5,6,2] [] Required := by
  refine priced 10000 [(148,p 0x21418b20c50c624c9683954cf34618830c2),(51,p 0x21418b1ac50c624b96839544f34618830c2),(100,p 0x213d8b18c50c624b96839344f34518828c2),(244,p 0x21398b18c50c624b94839344f34518828c2),(99,p 0x21398b18c50c624b94839344f2c518828c2),(300,p 0xe98c58c628a9283913cd24418820c2),(191,p 0x64c62c990838f34b24318818c2),(4,p 0x64c62c990838f34b1c318818c2),(4,p 0x64c62c890838f34b1c318818c2),(144,p 0x64c62c890838f3491c318818c2),(78,p 0x318c10840d2c91c318818c2),(27,p 0x631821081a59218c6)] ?_
  decide +kernel

theorem step58535 : Forces 17 181 14 [1,3,0,0,0,0,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75131⟩, step75132⟩, step75133⟩, step75134⟩, True.intro⟩, step75135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75136⟩, step75137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34890 : Forces 17 181 13 [1,3,0,0,0,0,7,0,9,12,10,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58535
  decide +kernel

theorem step34891 : Forces 17 181 13 [1,3,0,0,0,0,7,0,9,0,10,12,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x8506b0735664c524b94839344f2c518828c2),(477,p 0x1ad697294910840f2c91c318818c2),(476,p 0x318c)] ?_
  decide +kernel

theorem step34892 : Forces 17 181 13 [1,3,0,0,0,0,7,0,9,0,10,0,12,5,6,2] [] Required := by
  refine priced 10001 [(148,p 0x42831684c524c9683954cf34618830c2),(51,p 0x4283166cc524b96839544f34618830c2),(100,p 0x427b1664c524b96839344f34518828c2),(244,p 0x42731664c524b94839344f34518828c2),(99,p 0x42731664c524b94839344f2c518828c2),(300,p 0x3a631664b524a9283913cd24418820c2),(191,p 0x3263165ca524990838f34b24318818c2),(4,p 0x3263165ca524990838f34b1c318818c2),(4,p 0x3263165ca524890838f34b1c318818c2),(144,p 0x3263165ca524890838f3491c318818c2),(78,p 0x6318294a10840d2c91c318818c2),(27,p 0xc630529421081a59218c6)] ?_
  decide +kernel

theorem step7006 : Forces 17 181 11 [1,3,0,0,0,0,7,0,9,0,0,10,0,5,6,2] [] Required := by
  refine priced 10002 [(149,p 0x10a0d6217cd524c9883954d13c718838c2),(597,p 0x10a0d61d64c524b94839344f2c518828c2),(150,p 0x10a0d61b64c524a9483933cd2c418820c2),(298,p 0x6b5a655294910840f2c91c318818c2),(149,p 0x655294910840f2c91c318818c2)] ?_
  decide +kernel

theorem step7007 : Forces 17 181 11 [1,3,0,0,0,0,7,0,9,0,0,0,10,5,6,2] [] Required := by
  refine priced 10000 [(2,p 0x86184c524c98839755344718838c2),(46,p 0x86184c524c9883954d13c618830c2),(2,p 0x8617cc524c9683954d13c618830c2),(78,p 0x8616cc524b96839544f34618830c2),(321,p 0x86164c524b94839344f34518828c2),(379,p 0x7d964b524a9283913cd2c418820c2),(81,p 0x6d964b524a9283913cb24418820c2),(308,p 0x6595cb524a90838f3cb1c318818c2),(14,p 0x195ca528890838f3491c318818c2),(43,p 0x657294a10840d2c91c318818c2),(740,p 0xcae529421081a59218c6),(224,p 0x195ca528421018c61218c6)] ?_
  decide +kernel

theorem step7008 : Forces 17 181 11 [1,3,0,0,0,0,7,0,0,9,0,0,0,5,6,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a32c9683954cf34618830c2),(4,p 0x21861356a32b96839544f34618830c2),(12,p 0x2185d356a32b94839344f34518828c2),(8,p 0x216d9316a2ea9283913cb24418820c2),(4,p 0x1b6592d6a2a890838f3491c318818c2),(2,p 0x1b64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step7009 : Forces 17 181 11 [1,3,10,0,0,0,7,0,0,9,0,0,0,5,6,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step34893 : Forces 17 181 13 [1,3,0,10,0,0,7,0,0,9,0,0,0,5,6,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41caa6394834618830c2),(4,p 0x10c309ab5195cb41caa2394834618830c2),(12,p 0x10c2e9ab5195ca41c9a2394834518828c2),(8,p 0x10b6c98b51754941c89e294824418820c2),(4,p 0x36cb25ad455121071e314a1c318818c2),(2,p 0x36c96b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step34894 : Forces 17 181 13 [1,3,12,10,0,0,7,0,0,9,0,0,0,5,6,2] [] Required := by
  refine priced 10000 [(18,p 0x86184e5a8db25a0e55320a41051872883942),(114,p 0x86184d5a8db25a0e5531ca40e51872883942),(18,p 0x86184d5a8cb25a0e5531ca40e51872883942),(246,p 0x86174d5a8cae520e55118a40c51862883142),(13,p 0x86174d5a8cae520e4d118a40c51852882942),(42,p 0x85d6cc5a8bae4a0e44f18a40a51852882942),(464,p 0x2175b316a2ea9283913c52902946),(41,p 0x216db316a2ea9283913c52902946),(5,p 0x1d6d9316a2a990838f3452902946),(36,p 0x1b6d9316a2a990838f3452902946),(5,p 0x1b6d92d6a2a990838f3452902946),(39,p 0x1b6592d6a2a990838f3452902946),(4,p 0x36cb25ad455321071e314a),(41,p 0x36cb25ad455321071e294a),(91,p 0x36cb25ad44d121071a294a),(5,p 0xdb262d64d121071a294a),(986,p 0x36c96b59321081a294a),(135,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step34895 : Forces 17 181 13 [1,3,0,10,12,0,7,0,0,9,0,0,0,5,6,2] [] Required := by
  refine priced 10000 [(45,p 0x86184e5a8cb25a0e54931441883c718838c2),(728,p 0x86174d5a8cae520e4c8314398834518828c2),(45,p 0x85d64c5a8cae520e4c831439882c518828c2),(137,p 0x85d64c5a8caa520e44731439882c518828c2),(45,p 0x85d64c5a8baa520e44731439882c518828c2),(227,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step34896 : Forces 17 181 13 [1,3,0,10,0,12,7,0,0,9,0,0,0,5,6,2] [] Required := by
  refine priced 10001 [(167,p 0x8618505a8cb2620e2d062641483c718838c2),(166,p 0x86184e5a8cae5a0e29062241483c718838c2),(834,p 0x85d64c5a8baa4a0e21061e314824418820c2),(333,p 0x64b5ac4a52)] ?_
  decide +kernel

theorem step34897 : Forces 17 181 13 [1,3,0,10,0,0,7,12,0,9,0,0,0,5,6,2] [] Required := by
  refine priced 10000 [(729,p 0x86174c5a8c96940a49c9a239482c518828c2),(104,p 0x85d64c5a8b94940949c89e31482c518828c2),(209,p 0x85b64c5a8b94940949c89e294824418820c2),(208,p 0x85b64c5a8a92940949c89a294824418820c2),(417,p 0x192d6b1a294a),(104,p 0x64b5ac318c),(416,p 0xb5ac318c),(105,p 0x5ad6)] ?_
  decide +kernel

theorem step34898 : Forces 17 181 13 [1,3,0,10,0,0,7,0,12,9,0,0,0,5,6,2] [] Required := by
  refine priced 10000 [(417,p 0x86174c5a862d25ca41c9a239482c518828c2),(416,p 0x8616cc5a862d254a41c99e39482c518828c2),(417,p 0x85b64c5a85ad254941c89e294824418820c2),(417,p 0x192d6b1a294a)] ?_
  decide +kernel

theorem step75138 : Forces 17 181 15 [1,3,0,10,0,0,7,0,0,9,12,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step75139 : Forces 17 181 15 [1,3,14,10,0,0,7,0,0,9,12,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61321081a294a)] ?_
  decide +kernel

theorem step75140 : Forces 17 181 15 [1,3,0,10,14,0,7,0,0,9,12,0,0,5,6,2] [] Required := by
  refine priced 10001 [(124,p 0x430a0c58e628cb25a0e54931441883c718838c2),(311,p 0x4309cc58d628cae520e4c8314398834518828c2),(372,p 0x4309cc58c628cae520e4c831439882c518828c2),(187,p 0x42e98c58c628baa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step75141 : Forces 17 181 15 [1,3,0,10,0,14,7,0,0,9,12,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step75142 : Forces 17 181 15 [1,3,0,10,0,0,7,14,0,9,12,0,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step75143 : Forces 17 181 15 [1,3,0,10,0,0,7,0,14,9,12,0,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x4309cc58c62863125ca41c99e39482c518828c2),(666,p 0x216cc62c631454941c89e314824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step94115 : Forces 17 181 16 [1,3,0,10,0,0,7,0,0,9,12,14,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step94116 : Forces 17 181 16 [1,3,15,10,0,0,7,0,0,9,12,14,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1ad69321081a294a)] ?_
  decide +kernel

theorem step94117 : Forces 17 181 16 [1,3,0,10,15,0,7,0,0,9,12,14,0,5,6,2] [] Required := by
  refine priced 10002 [(192,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(481,p 0x10a0d60d6accae520e4c831439882c518828c2),(289,p 0x10a0d60d6accaa520e44731439882c518828c2),(192,p 0x990840631818c6)] ?_
  decide +kernel

theorem step118772 : Forces 17 181 17 [1,3,0,10,0,15,7,0,0,9,12,14,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step118773 : Forces 17 181 17 [1,3,16,10,0,15,7,0,0,9,12,14,0,5,6,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step118774 : Forces 17 181 17 [1,3,0,10,16,15,7,0,0,9,12,14,0,5,6,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step149428 : Forces 17 181 18 [1,3,0,10,0,15,7,16,0,9,12,14,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step149429 : Forces 17 181 18 [1,3,17,10,0,15,7,16,0,9,12,14,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step149430 : Forces 17 181 18 [1,3,0,10,17,15,7,16,0,9,12,14,0,5,6,2] [] Required := by
  refine priced 10000 [(625,p 0x42835841ab20d519312816938a4984a4a3c718838c2),(208,p 0x4a521c318818c2)] ?_
  decide +kernel

theorem step149431 : Forces 17 181 18 [1,3,0,10,0,15,7,16,17,9,12,14,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step149432 : Forces 17 181 18 [1,3,0,10,0,15,7,16,0,9,12,14,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step118775 : Forces 17 181 17 [1,3,0,10,0,15,7,16,0,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step149428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149429⟩, True.intro⟩, step149430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149433 : Forces 17 181 18 [1,3,0,10,0,15,7,0,16,9,12,14,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step149434 : Forces 17 181 18 [1,3,17,10,0,15,7,0,16,9,12,14,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step170206 : Forces 17 181 19 [1,3,0,10,17,15,7,0,16,9,12,14,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170207 : Forces 17 181 19 [1,3,18,10,17,15,7,0,16,9,12,14,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step170208 : Forces 17 181 19 [1,3,0,10,17,15,7,18,16,9,12,14,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step170209 : Forces 17 181 19 [1,3,0,10,17,15,7,0,16,9,12,14,18,5,6,2] [] Required := by
  refine collision 8 11 11 14 37 ?_
  decide +kernel

theorem step149435 : Forces 17 181 18 [1,3,0,10,17,15,7,0,16,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step170206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170210 : Forces 17 181 19 [1,3,0,10,0,15,7,17,16,9,12,14,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step170211 : Forces 17 181 19 [1,3,18,10,0,15,7,17,16,9,12,14,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step170212 : Forces 17 181 19 [1,3,0,10,18,15,7,17,16,9,12,14,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 33 ?_
  decide +kernel

theorem step170213 : Forces 17 181 19 [1,3,0,10,0,15,7,17,16,9,12,14,18,5,6,2] [] Required := by
  refine collision 8 11 11 14 37 ?_
  decide +kernel

theorem step149436 : Forces 17 181 18 [1,3,0,10,0,15,7,17,16,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step170210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170211⟩, True.intro⟩, step170212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149437 : Forces 17 181 18 [1,3,0,10,0,15,7,0,16,9,12,14,17,5,6,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step118776 : Forces 17 181 17 [1,3,0,10,0,15,7,0,16,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step149433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149434⟩, True.intro⟩, step149435⟩, True.intro⟩, True.intro⟩, step149436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118777 : Forces 17 181 17 [1,3,0,10,0,15,7,0,0,9,12,14,16,5,6,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step94118 : Forces 17 181 16 [1,3,0,10,0,15,7,0,0,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step118772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118773⟩, True.intro⟩, step118774⟩, True.intro⟩, True.intro⟩, step118775⟩, step118776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118778 : Forces 17 181 17 [1,3,0,10,0,0,7,15,0,9,12,14,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step118779 : Forces 17 181 17 [1,3,16,10,0,0,7,15,0,9,12,14,0,5,6,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step118780 : Forces 17 181 17 [1,3,0,10,16,0,7,15,0,9,12,14,0,5,6,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step149438 : Forces 17 181 18 [1,3,0,10,0,16,7,15,0,9,12,14,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step149439 : Forces 17 181 18 [1,3,17,10,0,16,7,15,0,9,12,14,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step170214 : Forces 17 181 19 [1,3,0,10,17,16,7,15,0,9,12,14,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step170215 : Forces 17 181 19 [1,3,18,10,17,16,7,15,0,9,12,14,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step170216 : Forces 17 181 19 [1,3,0,10,17,16,7,15,18,9,12,14,0,5,6,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step170217 : Forces 17 181 19 [1,3,0,10,17,16,7,15,0,9,12,14,18,5,6,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step149440 : Forces 17 181 18 [1,3,0,10,17,16,7,15,0,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step170214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149441 : Forces 17 181 18 [1,3,0,10,0,16,7,15,17,9,12,14,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step149442 : Forces 17 181 18 [1,3,0,10,0,16,7,15,0,9,12,14,17,5,6,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step118781 : Forces 17 181 17 [1,3,0,10,0,16,7,15,0,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step149438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149439⟩, True.intro⟩, step149440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118782 : Forces 17 181 17 [1,3,0,10,0,0,7,15,16,9,12,14,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x10a0d60e6ac9a239482c518828c2),(666,p 0x84d6b089e294824418820c2),(667,p 0x1a294a)] ?_
  decide +kernel

theorem step118783 : Forces 17 181 17 [1,3,0,10,0,0,7,15,0,9,12,14,16,5,6,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step94119 : Forces 17 181 16 [1,3,0,10,0,0,7,15,0,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step118778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118779⟩, True.intro⟩, step118780⟩, step118781⟩, True.intro⟩, True.intro⟩, step118782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118784 : Forces 17 181 17 [1,3,0,10,0,0,7,0,15,9,12,14,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41caa6394834618830c2),(4,p 0x10a0d6106ac6b545cb41caa2394834618830c2),(12,p 0x10a0d60e6ac6b545ca41c9a2394834518828c2),(8,p 0x426b5854941c89e294824418820c2),(4,p 0x1ad69121071e314a1c318818c2),(2,p 0x6b5a21081a294a1c318818c2)] ?_
  decide +kernel

theorem step118785 : Forces 17 181 17 [1,3,16,10,0,0,7,0,15,9,12,14,0,5,6,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step118786 : Forces 17 181 17 [1,3,0,10,16,0,7,0,15,9,12,14,0,5,6,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step149443 : Forces 17 181 18 [1,3,0,10,0,16,7,0,15,9,12,14,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step149444 : Forces 17 181 18 [1,3,17,10,0,16,7,0,15,9,12,14,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step149445 : Forces 17 181 18 [1,3,0,10,17,16,7,0,15,9,12,14,0,5,6,2] [] Required := by
  refine collision 3 7 8 12 50 ?_
  decide +kernel

theorem step149446 : Forces 17 181 18 [1,3,0,10,0,16,7,17,15,9,12,14,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step149447 : Forces 17 181 18 [1,3,0,10,0,16,7,0,15,9,12,14,17,5,6,2] [] Required := by
  refine collision 8 11 11 14 36 ?_
  decide +kernel

theorem step118787 : Forces 17 181 17 [1,3,0,10,0,16,7,0,15,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step149443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149444⟩, True.intro⟩, step149445⟩, True.intro⟩, True.intro⟩, step149446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118788 : Forces 17 181 17 [1,3,0,10,0,0,7,16,15,9,12,14,0,5,6,2] [] Required := by
  refine priced 10001 [(667,p 0x10a0d60e6ac9a239482c518828c2),(666,p 0x84d6b089e294824418820c2),(667,p 0x1a294a)] ?_
  decide +kernel

theorem step118789 : Forces 17 181 17 [1,3,0,10,0,0,7,0,15,9,12,14,16,5,6,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step94120 : Forces 17 181 16 [1,3,0,10,0,0,7,0,15,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step118784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118785⟩, True.intro⟩, step118786⟩, step118787⟩, True.intro⟩, step118788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94121 : Forces 17 181 16 [1,3,0,10,0,0,7,0,0,9,12,14,15,5,6,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step75144 : Forces 17 181 15 [1,3,0,10,0,0,7,0,0,9,12,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step94115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94116⟩, True.intro⟩, step94117⟩, step94118⟩, True.intro⟩, step94119⟩, step94120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75145 : Forces 17 181 15 [1,3,0,10,0,0,7,0,0,9,12,0,14,5,6,2] [] Required := by
  refine priced 10000 [(444,p 0x21418b1ac5195cb41c9a239482c518828c2),(149,p 0x21358b18c51754941c89e39482c518828c2),(740,p 0xe98c5974c941c89e314824418820c2),(74,p 0x18c61544841c79629481c318818c2),(371,p 0x1321081a294a)] ?_
  decide +kernel

theorem step58536 : Forces 17 181 14 [1,3,0,10,0,0,7,0,0,9,12,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75139⟩, True.intro⟩, step75140⟩, step75141⟩, True.intro⟩, step75142⟩, step75143⟩, True.intro⟩, True.intro⟩, step75144⟩, step75145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34899 : Forces 17 181 13 [1,3,0,10,0,0,7,0,0,9,12,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58536
  decide +kernel

theorem step75146 : Forces 17 181 15 [1,3,0,10,0,0,7,0,0,9,0,12,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step75147 : Forces 17 181 15 [1,3,14,10,0,0,7,0,0,9,0,12,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59321081a294a)] ?_
  decide +kernel

theorem step75148 : Forces 17 181 15 [1,3,0,10,14,0,7,0,0,9,0,12,0,5,6,2] [] Required := by
  refine priced 10003 [(526,p 0x42835874d5a8cae520e4c8314398834518828c2),(351,p 0x4283586cc5a8cae520e4c831439882c518828c2),(176,p 0x42735864c5a8baa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step75149 : Forces 17 181 15 [1,3,0,10,0,14,7,0,0,9,0,12,0,5,6,2] [] Required := by
  refine priced 9997 [(294,p 0x4283588505a8cb25a0e29062641483c718838c2),(882,p 0x42735864c5a8baa4a0e21061e314824418820c2),(295,p 0xb5ac990840529418c6),(294,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step75150 : Forces 17 181 15 [1,3,0,10,0,0,7,14,0,9,0,12,0,5,6,2] [] Required := by
  refine priced 10000 [(741,p 0x42835874c5a8c96940a49c9a239482c518828c2),(123,p 0x4283586cc5a8b94940a49c89e39482c518828c2),(247,p 0x42735864c5a8b94940949c89e314824418820c2),(247,p 0x5ad625291e294a1c318818c2),(494,p 0xb5ac318c)] ?_
  decide +kernel

theorem step75151 : Forces 17 181 15 [1,3,0,10,0,0,7,0,14,9,0,12,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x42835874c5a862d25ca41c9a239482c518828c2),(1,p 0x42735864c5a85ad254941c89e31482c418820c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step94122 : Forces 17 181 16 [1,3,0,10,0,0,7,0,0,9,14,12,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step94123 : Forces 17 181 16 [1,3,15,10,0,0,7,0,0,9,14,12,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x1cd69544841c7962948)] ?_
  decide +kernel

theorem step94124 : Forces 17 181 16 [1,3,0,10,15,0,7,0,0,9,14,12,0,5,6,2] [] Required := by
  refine priced 10002 [(192,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(481,p 0x10a0d60d6accae520e4c831439882c518828c2),(289,p 0x10a0d60d6accaa520e44731439882c518828c2),(192,p 0x990840631818c6)] ?_
  decide +kernel

theorem step118790 : Forces 17 181 17 [1,3,0,10,0,15,7,0,0,9,14,12,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step118791 : Forces 17 181 17 [1,3,16,10,0,15,7,0,0,9,14,12,0,5,6,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step118792 : Forces 17 181 17 [1,3,0,10,16,15,7,0,0,9,14,12,0,5,6,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step118793 : Forces 17 181 17 [1,3,0,10,0,15,7,16,0,9,14,12,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step118794 : Forces 17 181 17 [1,3,0,10,0,15,7,0,16,9,14,12,0,5,6,2] [] Required := by
  refine priced 10004 [(488,p 0x42835839ab2e520e25062239482c518828c2),(244,p 0x42835835ab2a520e21061e39482c518828c2),(488,p 0x2139ac2a4a0e21061e314824418820c2),(487,p 0x10840529418c6)] ?_
  decide +kernel

theorem step118795 : Forces 17 181 17 [1,3,0,10,0,15,7,0,0,9,14,12,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step94125 : Forces 17 181 16 [1,3,0,10,0,15,7,0,0,9,14,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step118790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118791⟩, True.intro⟩, step118792⟩, True.intro⟩, True.intro⟩, step118793⟩, step118794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94126 : Forces 17 181 16 [1,3,0,10,0,0,7,15,0,9,14,12,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d60e6acc96940a49c9a239482c518828c2),(1,p 0x84e6b0b94940949c89e31482c418820c2)] ?_
  decide +kernel

theorem step94127 : Forces 17 181 16 [1,3,0,10,0,0,7,0,15,9,14,12,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x8506b073565ca41c99e39482c518828c2),(1,p 0x421034529418c6)] ?_
  decide +kernel

theorem step94128 : Forces 17 181 16 [1,3,0,10,0,0,7,0,0,9,14,12,15,5,6,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step75152 : Forces 17 181 15 [1,3,0,10,0,0,7,0,0,9,14,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step94122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94123⟩, True.intro⟩, step94124⟩, step94125⟩, True.intro⟩, step94126⟩, step94127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75153 : Forces 17 181 15 [1,3,0,10,0,0,7,0,0,9,0,12,14,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step58537 : Forces 17 181 14 [1,3,0,10,0,0,7,0,0,9,0,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step75146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75147⟩, True.intro⟩, step75148⟩, step75149⟩, True.intro⟩, step75150⟩, step75151⟩, True.intro⟩, step75152⟩, True.intro⟩, step75153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34900 : Forces 17 181 13 [1,3,0,10,0,0,7,0,0,9,0,12,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58537
  decide +kernel

theorem step34901 : Forces 17 181 13 [1,3,0,10,0,0,7,0,0,9,0,0,12,5,6,2] [] Required := by
  refine priced 10000 [(148,p 0x430a0b51964b41caa6394834618830c2),(51,p 0x4309ab5195cb41caa2394834618830c2),(100,p 0x42f98b5195cb41c9a2394834518828c2),(244,p 0x42e98b5195ca41c9a2394834518828c2),(99,p 0x42e98b5195ca41c9a239482c518828c2),(300,p 0x3ac98b51754941c89e314824418820c2),(191,p 0x32c96b5154c841c79a294824318818c2),(4,p 0x32c96b5154c841c79a29481c318818c2),(4,p 0x32c96b51544841c79a29481c318818c2),(144,p 0xcb25ad455121071e314a1c318818c2),(78,p 0xc96b59321081a294a1c318818c2),(27,p 0x192d6b26421034529418c6)] ?_
  decide +kernel

theorem step17436 : Forces 17 181 12 [1,3,0,10,0,0,7,0,0,9,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step34893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34894⟩, True.intro⟩, step34895⟩, step34896⟩, True.intro⟩, step34897⟩, step34898⟩, True.intro⟩, step34899⟩, step34900⟩, step34901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7010 : Forces 17 181 11 [1,3,0,10,0,0,7,0,0,9,0,0,0,5,6,2] [] Required := by
  refine advance 13 15 ?_ step17436
  decide +kernel

theorem step7011 : Forces 17 181 11 [1,3,0,0,10,0,7,0,0,9,0,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x10c2e98b5195ca41c990628f2c518828c2),(834,p 0xeb2c96b51544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7012 : Forces 17 181 11 [1,3,0,0,0,10,7,0,0,9,0,0,0,5,6,2] [] Required := by
  refine priced 10007 [(323,p 0x10c30a0b51b64b41c5a0c5513c718838c2),(322,p 0x10bec98b51754941c420c3cd24418820c2),(323,p 0x10bac98b51754941c420c3cd24418820c2),(322,p 0x6d92d6b2642102c91c318818c2),(323,p 0x325ad64c842059218c6)] ?_
  decide +kernel

theorem step7013 : Forces 17 181 11 [1,3,0,0,0,0,7,10,0,9,0,0,0,5,6,2] [] Required := by
  refine priced 9998 [(108,p 0x10c30a0b51931281893975513c718838c2),(398,p 0x10c2e9ab5192d2816939344f2c518828c2),(253,p 0x10c2d98b5172d2814939344f2c518828c2),(48,p 0x10bac98b51729281493913cb24418820c2),(169,p 0x10bac98b51529281293913cb24418820c2),(313,p 0x1b6572d6a12948f2c91c318818c2),(12,p 0x192d6b12948f2c91c318818c2),(241,p 0x192d6b1a59218c6)] ?_
  decide +kernel

theorem step7014 : Forces 17 181 11 [1,3,0,0,0,0,7,0,10,9,0,0,0,5,6,2] [] Required := by
  refine priced 9999 [(79,p 0x10c30a0b50e5a4c9883975513c718838c2),(715,p 0x10c2e98b50c5a4b94839344f2c518828c2),(158,p 0x10bac98b50b5a4a9283913cd24418820c2),(477,p 0x1b6572d6a10840f2c91c318818c2),(79,p 0xb5ac6962108),(79,p 0x5ad6)] ?_
  decide +kernel

end Pure17L181
