import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89994 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,8,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step89995 : Forces 17 181 15 [1,3,14,0,12,0,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step112895 : Forces 17 181 16 [1,3,0,14,12,0,10,0,0,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step112896 : Forces 17 181 16 [1,3,15,14,12,0,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831465931072e518a24c41061873083982),(46,p 0x2185062c831465931072a498a20c40e61863083182),(2,p 0x2185062c7b146592d072a498a20c40e61863083182),(78,p 0x2185062c6b146572d072a418a1cc40c61863083182),(321,p 0x861418b18c5195ca41c99062873103186),(379,p 0x42f98c58c628baa4a0e4473143188),(81,p 0x216cc62c63145d5250722398a),(308,p 0x10b263165d521071e398a),(14,p 0x3663184d121071e318a),(29,p 0x3663184c8420318c),(754,p 0x63184c8420318c),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step142871 : Forces 17 181 17 [1,3,0,14,12,15,10,0,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step142872 : Forces 17 181 17 [1,3,16,14,12,15,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c264210)] ?_
  decide +kernel

theorem step142873 : Forces 17 181 17 [1,3,0,14,12,15,10,16,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step175237 : Forces 17 181 19 [1,3,0,14,12,15,10,0,16,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step175238 : Forces 17 181 19 [1,3,18,14,12,15,10,0,16,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304210)] ?_
  decide +kernel

theorem step175239 : Forces 17 181 19 [1,3,0,14,12,15,10,18,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 7 7 11 51 ?_
  decide +kernel

theorem step175240 : Forces 17 181 19 [1,3,0,14,12,15,10,0,16,8,9,18,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step175241 : Forces 17 181 19 [1,3,0,14,12,15,10,0,16,8,9,0,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step165812 : Forces 17 181 18 [1,3,0,14,12,15,10,0,16,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175240⟩, step175241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142874 : Forces 17 181 17 [1,3,0,14,12,15,10,0,16,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165812
  decide +kernel

theorem step142875 : Forces 17 181 17 [1,3,0,14,12,15,10,0,0,8,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step142876 : Forces 17 181 17 [1,3,0,14,12,15,10,0,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112897 : Forces 17 181 16 [1,3,0,14,12,15,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142873⟩, step142874⟩, True.intro⟩, True.intro⟩, step142875⟩, step142876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142877 : Forces 17 181 17 [1,3,0,14,12,0,10,15,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142878 : Forces 17 181 17 [1,3,16,14,12,0,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step142879 : Forces 17 181 17 [1,3,0,14,12,16,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step175242 : Forces 17 181 19 [1,3,0,14,12,0,10,15,16,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step175243 : Forces 17 181 19 [1,3,18,14,12,0,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 0 5 7 11 48 ?_
  decide +kernel

theorem step177458 : Forces 17 181 20 [1,3,0,14,12,18,10,15,16,8,9,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177459 : Forces 17 181 20 [1,3,19,14,12,18,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step177460 : Forces 17 181 20 [1,3,0,14,12,18,10,15,16,8,9,19,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step177461 : Forces 17 181 20 [1,3,0,14,12,18,10,15,16,8,9,0,19,6,5,2] [] Required := by
  refine collision 4 6 12 15 30 ?_
  decide +kernel

theorem step175244 : Forces 17 181 19 [1,3,0,14,12,18,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177460⟩, step177461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175245 : Forces 17 181 19 [1,3,0,14,12,0,10,15,16,8,9,18,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5444831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step175246 : Forces 17 181 19 [1,3,0,14,12,0,10,15,16,8,9,0,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step165813 : Forces 17 181 18 [1,3,0,14,12,0,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175243⟩, True.intro⟩, True.intro⟩, step175244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175245⟩, step175246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142880 : Forces 17 181 17 [1,3,0,14,12,0,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165813
  decide +kernel

theorem step142881 : Forces 17 181 17 [1,3,0,14,12,0,10,15,0,8,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step142882 : Forces 17 181 17 [1,3,0,14,12,0,10,15,0,8,9,0,16,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x85062c731464b4a05a4e4c831439882c518828c2),(1250,p 0xc98c59525281e318a1c318818c2),(833,p 0x32631629291e318a1c318818c2)] ?_
  decide +kernel

theorem step112898 : Forces 17 181 16 [1,3,0,14,12,0,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142878⟩, True.intro⟩, True.intro⟩, step142879⟩, True.intro⟩, True.intro⟩, step142880⟩, True.intro⟩, True.intro⟩, step142881⟩, step142882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142883 : Forces 17 181 17 [1,3,0,14,12,0,10,0,15,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step142884 : Forces 17 181 17 [1,3,16,14,12,0,10,0,15,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420318c)] ?_
  decide +kernel

theorem step142885 : Forces 17 181 17 [1,3,0,14,12,16,10,0,15,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step142886 : Forces 17 181 17 [1,3,0,14,12,0,10,16,15,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step142887 : Forces 17 181 17 [1,3,0,14,12,0,10,0,15,8,9,16,0,6,5,2] [] Required := by
  refine priced 10006 [(313,p 0x8506b07b5635aa2e5a0e4c831439882c518828c2),(625,p 0x42835839ab2e520e44731439882c518828c2),(1562,p 0x10840631818c6)] ?_
  decide +kernel

theorem step142888 : Forces 17 181 17 [1,3,0,14,12,0,10,0,15,8,9,0,16,6,5,2] [] Required := by
  refine priced 9999 [(128,p 0x85062c83143989325a0e549314418834618830c2),(385,p 0x84e62c6b1431892e520e44731439882c518828c2),(1666,p 0xc98c59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step112899 : Forces 17 181 16 [1,3,0,14,12,0,10,0,15,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142884⟩, True.intro⟩, True.intro⟩, step142885⟩, True.intro⟩, step142886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142887⟩, step142888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112900 : Forces 17 181 16 [1,3,0,14,12,0,10,0,0,8,9,15,0,6,5,2] [] Required := by
  refine priced 10005 [(345,p 0x2141ac20d58f6a8cae5a0e4c8314398834618830c2),(345,p 0x2141ac20d58e6a8cae5a0e4c8314398834518828c2),(2413,p 0x990840631818c6)] ?_
  decide +kernel

theorem step112901 : Forces 17 181 16 [1,3,0,14,12,0,10,0,0,8,9,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step89996 : Forces 17 181 15 [1,3,0,14,12,0,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112896⟩, True.intro⟩, True.intro⟩, step112897⟩, True.intro⟩, step112898⟩, step112899⟩, True.intro⟩, True.intro⟩, step112900⟩, step112901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89997 : Forces 17 181 15 [1,3,0,0,12,14,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c590628db25a0e2d061482913c718838c2),(513,p 0x1d318c2a890838b1c318818c2),(256,p 0x6cc63099084091c318818c2)] ?_
  decide +kernel

theorem step112902 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112903 : Forces 17 181 16 [1,3,15,0,12,0,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step142889 : Forces 17 181 17 [1,3,0,15,12,0,10,14,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142890 : Forces 17 181 17 [1,3,16,15,12,0,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step175247 : Forces 17 181 19 [1,3,0,15,12,16,10,14,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175248 : Forces 17 181 19 [1,3,18,15,12,16,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step175249 : Forces 17 181 19 [1,3,0,15,12,16,10,14,18,8,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step175250 : Forces 17 181 19 [1,3,0,15,12,16,10,14,0,8,9,18,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step175251 : Forces 17 181 19 [1,3,0,15,12,16,10,14,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step165814 : Forces 17 181 18 [1,3,0,15,12,16,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175249⟩, True.intro⟩, True.intro⟩, step175250⟩, step175251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142891 : Forces 17 181 17 [1,3,0,15,12,16,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165814
  decide +kernel

theorem step142892 : Forces 17 181 17 [1,3,0,15,12,0,10,14,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142893 : Forces 17 181 17 [1,3,0,15,12,0,10,14,0,8,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0d6106ac835464c4a05a4e548314418834618830c2),(208,p 0x10a0d6106ac735464b4a05a4e4c831439882c518828c2),(417,p 0x1ad6894a4318c1c318818c2),(1875,p 0x12948631818c6)] ?_
  decide +kernel

theorem step142894 : Forces 17 181 17 [1,3,0,15,12,0,10,14,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112904 : Forces 17 181 16 [1,3,0,15,12,0,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142890⟩, True.intro⟩, True.intro⟩, step142891⟩, True.intro⟩, True.intro⟩, step142892⟩, True.intro⟩, True.intro⟩, step142893⟩, step142894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142895 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step142896 : Forces 17 181 17 [1,3,16,0,12,15,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step175252 : Forces 17 181 19 [1,3,0,16,12,15,10,14,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175253 : Forces 17 181 19 [1,3,18,16,12,15,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 37 ?_
  decide +kernel

theorem step177462 : Forces 17 181 20 [1,3,0,16,12,15,10,14,18,8,9,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177463 : Forces 17 181 20 [1,3,19,16,12,15,10,14,18,8,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 35 ?_
  decide +kernel

theorem step177464 : Forces 17 181 20 [1,3,0,16,12,15,10,14,18,8,9,19,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 28 ?_
  decide +kernel

theorem step177465 : Forces 17 181 20 [1,3,0,16,12,15,10,14,18,8,9,0,19,6,5,2] [] Required := by
  refine collision 7 9 12 16 32 ?_
  decide +kernel

theorem step175254 : Forces 17 181 19 [1,3,0,16,12,15,10,14,18,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177464⟩, step177465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175255 : Forces 17 181 19 [1,3,0,16,12,15,10,14,0,8,9,18,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step175256 : Forces 17 181 19 [1,3,0,16,12,15,10,14,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step165815 : Forces 17 181 18 [1,3,0,16,12,15,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175254⟩, True.intro⟩, True.intro⟩, step175255⟩, step175256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142897 : Forces 17 181 17 [1,3,0,16,12,15,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165815
  decide +kernel

theorem step142898 : Forces 17 181 17 [1,3,0,0,12,15,10,14,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142899 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,8,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step142900 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112905 : Forces 17 181 16 [1,3,0,0,12,15,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142896⟩, step142897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142898⟩, True.intro⟩, True.intro⟩, step142899⟩, step142900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112906 : Forces 17 181 16 [1,3,0,0,12,0,10,14,15,8,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x861398b1ac50c624990628f2c518828c2),(740,p 0x1d64c62c78c628b1c318818c2),(371,p 0x1b318c0c63091c318818c2),(741,p 0x63182108)] ?_
  decide +kernel

theorem step112907 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,8,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step112908 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,8,9,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step89998 : Forces 17 181 15 [1,3,0,0,12,0,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112903⟩, step112904⟩, True.intro⟩, step112905⟩, True.intro⟩, True.intro⟩, step112906⟩, True.intro⟩, True.intro⟩, step112907⟩, step112908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112909 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step112910 : Forces 17 181 16 [1,3,15,0,12,0,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step142901 : Forces 17 181 17 [1,3,0,15,12,0,10,0,14,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step142902 : Forces 17 181 17 [1,3,16,15,12,0,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step175257 : Forces 17 181 19 [1,3,0,15,12,16,10,0,14,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step175258 : Forces 17 181 19 [1,3,18,15,12,16,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step175259 : Forces 17 181 19 [1,3,0,15,12,16,10,18,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 28 ?_
  decide +kernel

theorem step175260 : Forces 17 181 19 [1,3,0,15,12,16,10,0,14,8,9,18,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step175261 : Forces 17 181 19 [1,3,0,15,12,16,10,0,14,8,9,0,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step165816 : Forces 17 181 18 [1,3,0,15,12,16,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175260⟩, step175261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142903 : Forces 17 181 17 [1,3,0,15,12,16,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165816
  decide +kernel

theorem step175262 : Forces 17 181 19 [1,3,0,15,12,0,10,16,14,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step175263 : Forces 17 181 19 [1,3,18,15,12,0,10,16,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step175264 : Forces 17 181 19 [1,3,0,15,12,18,10,16,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 30 ?_
  decide +kernel

theorem step175265 : Forces 17 181 19 [1,3,0,15,12,0,10,16,14,8,9,18,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step175266 : Forces 17 181 19 [1,3,0,15,12,0,10,16,14,8,9,0,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step165817 : Forces 17 181 18 [1,3,0,15,12,0,10,16,14,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175263⟩, True.intro⟩, True.intro⟩, step175264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175265⟩, step175266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142904 : Forces 17 181 17 [1,3,0,15,12,0,10,16,14,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165817
  decide +kernel

theorem step142905 : Forces 17 181 17 [1,3,0,15,12,0,10,0,14,8,9,16,0,6,5,2] [] Required := by
  refine priced 10006 [(313,p 0x8506b07b5635aa2e5a0e4c831439882c518828c2),(625,p 0x42835839ab2e520e44731439882c518828c2),(1562,p 0x10840631818c6)] ?_
  decide +kernel

theorem step142906 : Forces 17 181 17 [1,3,0,15,12,0,10,0,14,8,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112911 : Forces 17 181 16 [1,3,0,15,12,0,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142902⟩, True.intro⟩, True.intro⟩, step142903⟩, True.intro⟩, step142904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142905⟩, step142906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112912 : Forces 17 181 16 [1,3,0,0,12,15,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x2185062c83143989325a0e2d061482913c718838c2),(371,p 0x1f64c62c990838b1c318818c2),(1111,p 0x1d64c62c890838b1c318818c2),(370,p 0x84202108)] ?_
  decide +kernel

theorem step112913 : Forces 17 181 16 [1,3,0,0,12,0,10,15,14,8,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x861398b1ac50c624990628f2c518828c2),(740,p 0x1d64c62c78c628b1c318818c2),(371,p 0x1b318c0c63091c318818c2),(741,p 0x63182108)] ?_
  decide +kernel

theorem step112914 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,8,9,15,0,6,5,2] [] Required := by
  refine priced 10000 [(333,p 0x2141ac20d5906a8835264c41cb9462913c718838c2),(334,p 0x8506b06b565ca41c88e628d2c518828c2),(333,p 0x6b5a21080c63091c318818c2),(1000,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step112915 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,8,9,0,15,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x109cc58d62863125cb41c990628f34518828c2),(595,p 0x109cc58d62863125ca41c990628f34518828c2),(119,p 0x109cc58d62863125ca41c990628f2c518828c2),(238,p 0x3263164c841c78c628b1c318818c2),(119,p 0x63184c841c78c628b1c318818c2),(239,p 0x631844841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89999 : Forces 17 181 15 [1,3,0,0,12,0,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112910⟩, step112911⟩, True.intro⟩, step112912⟩, True.intro⟩, step112913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112914⟩, step112915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90000 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,8,9,14,0,6,5,2] [] Required := by
  refine priced 9997 [(357,p 0x42835841ab20d51b64b41ca9262913c618830c2),(357,p 0x42835839ab1ad5195ca41c890628f2c518828c2),(357,p 0x1321080c63091c318818c2),(715,p 0x26421018c61218c6),(357,p 0x990840631818c6)] ?_
  decide +kernel

theorem step90001 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,8,9,0,14,6,5,2] [] Required := by
  refine priced 10004 [(505,p 0x21418b1cc5195cb41ca90628f34618830c2),(152,p 0x21398b1ac5195cb41c990628f2c518828c2),(101,p 0x1f358b18c5175ca41c88e628d2c518828c2),(454,p 0x18c6154c841c78c628b1c318818c2),(101,p 0x18c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step71628 : Forces 17 181 14 [1,3,0,0,12,0,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89995⟩, step89996⟩, True.intro⟩, step89997⟩, True.intro⟩, step89998⟩, step89999⟩, True.intro⟩, True.intro⟩, step90000⟩, step90001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53435 : Forces 17 181 13 [1,3,0,0,12,0,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71628
  decide +kernel

theorem step53436 : Forces 17 181 13 [1,3,0,0,0,12,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(217,p 0x861418b20c51b64b41c5a0c4d13c718838c2),(218,p 0x861418b20c51b64b41c5a0c4d13c618830c2),(435,p 0x85b318b18c51754941c420c3cd24418820c2),(434,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step90002 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,8,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90003 : Forces 17 181 15 [1,3,14,0,0,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step112916 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step112917 : Forces 17 181 16 [1,3,15,14,0,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x631825291a294a)] ?_
  decide +kernel

theorem step142907 : Forces 17 181 17 [1,3,0,14,15,0,10,12,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142908 : Forces 17 181 17 [1,3,16,14,15,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step175267 : Forces 17 181 19 [1,3,0,14,15,16,10,12,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175268 : Forces 17 181 19 [1,3,18,14,15,16,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step175269 : Forces 17 181 19 [1,3,0,14,15,16,10,12,18,8,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step175270 : Forces 17 181 19 [1,3,0,14,15,16,10,12,0,8,9,18,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940b49c524c34618830c2),(1,p 0xd6b44a521c318818c2),(6,p 0x94a418c6)] ?_
  decide +kernel

theorem step175271 : Forces 17 181 19 [1,3,0,14,15,16,10,12,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step165818 : Forces 17 181 18 [1,3,0,14,15,16,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175269⟩, True.intro⟩, True.intro⟩, step175270⟩, step175271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142909 : Forces 17 181 17 [1,3,0,14,15,16,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165818
  decide +kernel

theorem step142910 : Forces 17 181 17 [1,3,0,14,15,0,10,12,16,8,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x4309ec58d62863124c831439882c518828c2),(1111,p 0x10b66316318a22398a24418820c2),(1112,p 0xc630318c)] ?_
  decide +kernel

theorem step142911 : Forces 17 181 17 [1,3,0,14,15,0,10,12,0,8,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0d6106ac835464c4a05a4e548314418834618830c2),(208,p 0x10a0d6106ac735464b4a05a4e4c831439882c518828c2),(417,p 0x1ad6894a4318c1c318818c2),(1875,p 0x12948631818c6)] ?_
  decide +kernel

theorem step142912 : Forces 17 181 17 [1,3,0,14,15,0,10,12,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112918 : Forces 17 181 16 [1,3,0,14,15,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142908⟩, True.intro⟩, True.intro⟩, step142909⟩, True.intro⟩, True.intro⟩, step142910⟩, True.intro⟩, True.intro⟩, step142911⟩, step142912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112919 : Forces 17 181 16 [1,3,0,14,0,15,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(317,p 0x2185062c831464c4a05a4e292622414834618830c2),(953,p 0x10b66316318a2e525025271e294824418820c2),(159,p 0xd98c6094a4294a1c318818c2),(634,p 0xc630294a)] ?_
  decide +kernel

theorem step112920 : Forces 17 181 16 [1,3,0,14,0,0,10,12,15,8,9,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x10c28316398a18c48c620aa239482c518828c2),(641,p 0x42d98c58c62889e294824418820c2),(513,p 0x318c1a294a)] ?_
  decide +kernel

theorem step112921 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,8,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac1ed58d6a8c96940b49c9a239482c518828c2),(555,p 0x84d6b0b94940949c89e294824418820c2),(556,p 0x6b5a25291a294a1c318818c2),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step112922 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,8,9,0,15,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a5234529418c6)] ?_
  decide +kernel

theorem step90004 : Forces 17 181 15 [1,3,0,14,0,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112917⟩, True.intro⟩, step112918⟩, step112919⟩, True.intro⟩, True.intro⟩, step112920⟩, True.intro⟩, True.intro⟩, step112921⟩, step112922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112923 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112924 : Forces 17 181 16 [1,3,15,0,14,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step142913 : Forces 17 181 17 [1,3,0,15,14,0,10,12,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142914 : Forces 17 181 17 [1,3,16,15,14,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step175272 : Forces 17 181 19 [1,3,0,15,14,16,10,12,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175273 : Forces 17 181 19 [1,3,18,15,14,16,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step175274 : Forces 17 181 19 [1,3,0,15,14,16,10,12,18,8,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step175275 : Forces 17 181 19 [1,3,0,15,14,16,10,12,0,8,9,18,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940b49c524c34618830c2),(1,p 0xd6b44a521c318818c2),(6,p 0x94a418c6)] ?_
  decide +kernel

theorem step175276 : Forces 17 181 19 [1,3,0,15,14,16,10,12,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step165819 : Forces 17 181 18 [1,3,0,15,14,16,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175274⟩, True.intro⟩, True.intro⟩, step175275⟩, step175276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142915 : Forces 17 181 17 [1,3,0,15,14,16,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165819
  decide +kernel

theorem step142916 : Forces 17 181 17 [1,3,0,15,14,0,10,12,16,8,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x4309ec58d62863124c831439882c518828c2),(1111,p 0x10b66316318a22398a24418820c2),(1112,p 0xc630318c)] ?_
  decide +kernel

theorem step142917 : Forces 17 181 17 [1,3,0,15,14,0,10,12,0,8,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0d6106ac835464c4a05a4e548314418834618830c2),(208,p 0x10a0d6106ac735464b4a05a4e4c831439882c518828c2),(417,p 0x1ad6894a4318c1c318818c2),(1875,p 0x12948631818c6)] ?_
  decide +kernel

theorem step142918 : Forces 17 181 17 [1,3,0,15,14,0,10,12,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112925 : Forces 17 181 16 [1,3,0,15,14,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142914⟩, True.intro⟩, True.intro⟩, step142915⟩, True.intro⟩, True.intro⟩, step142916⟩, True.intro⟩, True.intro⟩, step142917⟩, step142918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112926 : Forces 17 181 16 [1,3,0,0,14,15,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x2185062c831464c4a05a4e2d2612929134618830c2),(445,p 0x85b318b18c517292812938b24418820c2),(667,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step112927 : Forces 17 181 16 [1,3,0,0,14,0,10,12,15,8,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x861398b1ac50c624990628f2c518828c2),(740,p 0x1d64c62c78c628b1c318818c2),(371,p 0x1b318c0c63091c318818c2),(741,p 0x63182108)] ?_
  decide +kernel

theorem step112928 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,8,9,15,0,6,5,2] [] Required := by
  refine priced 80 [(3,p 0x2141ac20d5906a8c98940b49ca90629134618830c2),(2,p 0x2141ac20d58e6a8c96940b49c990628f2c518828c2),(1,p 0x1ad68a4a478c62891c318818c2),(3,p 0x6b5a25290c63091c318818c2),(14,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step112929 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,8,9,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90005 : Forces 17 181 15 [1,3,0,0,14,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112924⟩, step112925⟩, True.intro⟩, step112926⟩, True.intro⟩, True.intro⟩, step112927⟩, True.intro⟩, True.intro⟩, step112928⟩, step112929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90006 : Forces 17 181 15 [1,3,0,0,0,14,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x430a0c590628c98940b49c5a4c4d134618830c2),(445,p 0x216cc62c63145ca4a04a4e3cd24418820c2),(667,p 0x6cc6304a522c91c318818c2),(444,p 0x162108)] ?_
  decide +kernel

theorem step90007 : Forces 17 181 15 [1,3,0,0,0,0,10,12,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step90008 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,8,9,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816939544f2c518828c2),(666,p 0x35ad12948d2c91c318818c2),(667,p 0x12948d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step90009 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,8,9,0,14,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x21418b20c51931281693954512c518828c2),(1482,p 0x64c62ca92940f34b1c318818c2),(741,p 0x318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71629 : Forces 17 181 14 [1,3,0,0,0,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90003⟩, step90004⟩, step90005⟩, step90006⟩, True.intro⟩, True.intro⟩, step90007⟩, True.intro⟩, True.intro⟩, step90008⟩, step90009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53437 : Forces 17 181 13 [1,3,0,0,0,0,10,12,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71629
  decide +kernel

theorem step53438 : Forces 17 181 13 [1,3,0,0,0,0,10,0,12,8,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x861418b20c50e624c9883975513c718838c2),(702,p 0x42d98c58c628a92838f3cb24418820c2),(175,p 0x1b318c10840d2c91c318818c2),(351,p 0x162108)] ?_
  decide +kernel

theorem step53439 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,8,9,12,0,6,5,2] [] Required := by
  refine priced 9998 [(55,p 0x8506b0835641aa3ac9883974d13c718838c2),(55,p 0x8506b0835641aa32c9683954513c618830c2),(83,p 0x8506b0835639aa32c96839544f34518828c2),(468,p 0x8506b0835639aa32b94839344f34518828c2),(413,p 0x35ad2a890838f2c91c318818c2),(1708,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step53440 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,8,9,0,12,6,5,2] [] Required := by
  refine priced 10002 [(235,p 0x428316398a32b9683954d134518828c2),(236,p 0x427316358a32b94839344f34518828c2),(235,p 0x427316358a32b94839344f2c518828c2),(470,p 0x19318b2a890838f3491c318818c2),(589,p 0xc630990840d2c91c318818c2),(470,p 0x4c84206962108)] ?_
  decide +kernel

end Pure17L181
