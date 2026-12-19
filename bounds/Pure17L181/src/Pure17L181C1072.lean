import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89986 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,8,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step89987 : Forces 17 181 15 [1,3,14,12,0,0,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step112867 : Forces 17 181 16 [1,3,0,12,14,0,10,0,0,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step112868 : Forces 17 181 16 [1,3,15,12,14,0,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831465931072e518a24c41061873083982),(46,p 0x2185062c831465931072a498a20c40e61863083182),(2,p 0x2185062c7b146592d072a498a20c40e61863083182),(78,p 0x2185062c6b146572d072a418a1cc40c61863083182),(321,p 0x861418b18c5195ca41c99062873103186),(379,p 0x42f98c58c628baa4a0e4473143188),(81,p 0x216cc62c63145d5250722398a),(308,p 0x10b263165d521071e398a),(14,p 0x3663184d121071e318a),(29,p 0x3663184c8420318c),(754,p 0x63184c8420318c),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step142823 : Forces 17 181 17 [1,3,0,12,14,15,10,0,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step142824 : Forces 17 181 17 [1,3,16,12,14,15,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c264210)] ?_
  decide +kernel

theorem step142825 : Forces 17 181 17 [1,3,0,12,14,15,10,16,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step175212 : Forces 17 181 19 [1,3,0,12,14,15,10,0,16,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step175213 : Forces 17 181 19 [1,3,18,12,14,15,10,0,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step175214 : Forces 17 181 19 [1,3,0,12,14,15,10,18,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 7 7 11 51 ?_
  decide +kernel

theorem step175215 : Forces 17 181 19 [1,3,0,12,14,15,10,0,16,8,9,18,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 51 ?_
  decide +kernel

theorem step175216 : Forces 17 181 19 [1,3,0,12,14,15,10,0,16,8,9,0,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step165807 : Forces 17 181 18 [1,3,0,12,14,15,10,0,16,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175215⟩, step175216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142826 : Forces 17 181 17 [1,3,0,12,14,15,10,0,16,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165807
  decide +kernel

theorem step142827 : Forces 17 181 17 [1,3,0,12,14,15,10,0,0,8,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step142828 : Forces 17 181 17 [1,3,0,12,14,15,10,0,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112869 : Forces 17 181 16 [1,3,0,12,14,15,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142825⟩, step142826⟩, True.intro⟩, True.intro⟩, step142827⟩, step142828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142829 : Forces 17 181 17 [1,3,0,12,14,0,10,15,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142830 : Forces 17 181 17 [1,3,16,12,14,0,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step142831 : Forces 17 181 17 [1,3,0,12,14,16,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step175217 : Forces 17 181 19 [1,3,0,12,14,0,10,15,16,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step175218 : Forces 17 181 19 [1,3,18,12,14,0,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step177454 : Forces 17 181 20 [1,3,0,12,14,18,10,15,16,8,9,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177455 : Forces 17 181 20 [1,3,19,12,14,18,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 1 5 7 11 48 ?_
  decide +kernel

theorem step177456 : Forces 17 181 20 [1,3,0,12,14,18,10,15,16,8,9,19,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step177457 : Forces 17 181 20 [1,3,0,12,14,18,10,15,16,8,9,0,19,6,5,2] [] Required := by
  refine collision 4 6 12 16 32 ?_
  decide +kernel

theorem step175219 : Forces 17 181 19 [1,3,0,12,14,18,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177456⟩, step177457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175220 : Forces 17 181 19 [1,3,0,12,14,0,10,15,16,8,9,18,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5444831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step175221 : Forces 17 181 19 [1,3,0,12,14,0,10,15,16,8,9,0,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step165808 : Forces 17 181 18 [1,3,0,12,14,0,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175218⟩, True.intro⟩, True.intro⟩, step175219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175220⟩, step175221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142832 : Forces 17 181 17 [1,3,0,12,14,0,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165808
  decide +kernel

theorem step142833 : Forces 17 181 17 [1,3,0,12,14,0,10,15,0,8,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step142834 : Forces 17 181 17 [1,3,0,12,14,0,10,15,0,8,9,0,16,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x85062c731464b4a05a4e4c831439882c518828c2),(1250,p 0xc98c59525281e318a1c318818c2),(833,p 0x32631629291e318a1c318818c2)] ?_
  decide +kernel

theorem step112870 : Forces 17 181 16 [1,3,0,12,14,0,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142830⟩, True.intro⟩, True.intro⟩, step142831⟩, True.intro⟩, True.intro⟩, step142832⟩, True.intro⟩, True.intro⟩, step142833⟩, step142834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142835 : Forces 17 181 17 [1,3,0,12,14,0,10,0,15,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step142836 : Forces 17 181 17 [1,3,16,12,14,0,10,0,15,8,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step142837 : Forces 17 181 17 [1,3,0,12,14,16,10,0,15,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step142838 : Forces 17 181 17 [1,3,0,12,14,0,10,16,15,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step142839 : Forces 17 181 17 [1,3,0,12,14,0,10,0,15,8,9,16,0,6,5,2] [] Required := by
  refine priced 10006 [(313,p 0x8506b07b5635aa2e5a0e4c831439882c518828c2),(625,p 0x42835839ab2e520e44731439882c518828c2),(1562,p 0x10840631818c6)] ?_
  decide +kernel

theorem step142840 : Forces 17 181 17 [1,3,0,12,14,0,10,0,15,8,9,0,16,6,5,2] [] Required := by
  refine priced 9999 [(128,p 0x85062c83143989325a0e549314418834618830c2),(385,p 0x84e62c6b1431892e520e44731439882c518828c2),(1666,p 0xc98c59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step112871 : Forces 17 181 16 [1,3,0,12,14,0,10,0,15,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142836⟩, True.intro⟩, True.intro⟩, step142837⟩, True.intro⟩, step142838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142839⟩, step142840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112872 : Forces 17 181 16 [1,3,0,12,14,0,10,0,0,8,9,15,0,6,5,2] [] Required := by
  refine priced 10000 [(317,p 0x2141ac20d5906a8db2620e54931441883c718838c2),(159,p 0x10a0d60e6accae520e44731439882c518828c2),(159,p 0x10a0d60e6accaa520e44731439882c518828c2),(159,p 0x10a0d60d6accaa520e44731439882c518828c2),(952,p 0x990840631818c6)] ?_
  decide +kernel

theorem step112873 : Forces 17 181 16 [1,3,0,12,14,0,10,0,0,8,9,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step89988 : Forces 17 181 15 [1,3,0,12,14,0,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112868⟩, True.intro⟩, True.intro⟩, step112869⟩, True.intro⟩, step112870⟩, step112871⟩, True.intro⟩, True.intro⟩, step112872⟩, step112873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112874 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step112875 : Forces 17 181 16 [1,3,15,12,0,14,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c8420294a)] ?_
  decide +kernel

theorem step112876 : Forces 17 181 16 [1,3,0,12,15,14,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 49 [(2,p 0x2185062c83146d92d0716830941442083c718838c2),(2,p 0x85b318b18c51754941c420c24418820c2),(1,p 0x85b318b18c5174c841c420c24418820c2),(1,p 0x63184c842018c6)] ?_
  decide +kernel

theorem step142841 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step142842 : Forces 17 181 17 [1,3,16,12,0,14,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step175222 : Forces 17 181 19 [1,3,0,12,16,14,10,15,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175223 : Forces 17 181 19 [1,3,18,12,16,14,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 30 ?_
  decide +kernel

theorem step175224 : Forces 17 181 19 [1,3,0,12,16,14,10,15,18,8,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x861418b20c50c624631034618830c2),(1111,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step175225 : Forces 17 181 19 [1,3,0,12,16,14,10,15,0,8,9,18,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d5906a8c98940b49c524c3c618830c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step175226 : Forces 17 181 19 [1,3,0,12,16,14,10,15,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step165809 : Forces 17 181 18 [1,3,0,12,16,14,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175224⟩, True.intro⟩, True.intro⟩, step175225⟩, step175226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142843 : Forces 17 181 17 [1,3,0,12,16,14,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165809
  decide +kernel

theorem step142844 : Forces 17 181 17 [1,3,0,12,0,14,10,15,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142845 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,8,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step142846 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,8,9,0,16,6,5,2] [] Required := by
  refine priced 9997 [(312,p 0x85062c831464c4a05a4e292626414834618830c2),(313,p 0x3a6316318a2e525025271e314824418820c2),(625,p 0xd98c59525281a294824318818c2),(625,p 0xc98c59525281a29481c318818c2)] ?_
  decide +kernel

theorem step112877 : Forces 17 181 16 [1,3,0,12,0,14,10,15,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142842⟩, True.intro⟩, step142843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142844⟩, True.intro⟩, True.intro⟩, step142845⟩, step142846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112878 : Forces 17 181 16 [1,3,0,12,0,14,10,0,15,8,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(175,p 0x2185062c8314398932620e2d062641483c718838c2),(176,p 0x2185062c83143989325a0e2d062641483c718838c2),(526,p 0x10b66316318a2a4a0e21061e314824418820c2),(263,p 0x859318b18c51321071a294824418820c2),(264,p 0x18c608420294a)] ?_
  decide +kernel

theorem step112879 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,8,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step112880 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,8,9,0,15,6,5,2] [] Required := by
  refine priced 10004 [(469,p 0x10a0c58e628cae5a0e25062239482c518828c2),(625,p 0x3263165d321071a294824318818c2),(1094,p 0x32631655121071a29481c318818c2),(156,p 0x4c8420294a)] ?_
  decide +kernel

theorem step89989 : Forces 17 181 15 [1,3,0,12,0,14,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112875⟩, True.intro⟩, step112876⟩, True.intro⟩, True.intro⟩, step112877⟩, step112878⟩, True.intro⟩, True.intro⟩, step112879⟩, step112880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112881 : Forces 17 181 16 [1,3,0,12,0,0,10,14,0,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step112882 : Forces 17 181 16 [1,3,15,12,0,0,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step142847 : Forces 17 181 17 [1,3,0,12,15,0,10,14,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142848 : Forces 17 181 17 [1,3,16,12,15,0,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step175227 : Forces 17 181 19 [1,3,0,12,15,16,10,14,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175228 : Forces 17 181 19 [1,3,18,12,15,16,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step175229 : Forces 17 181 19 [1,3,0,12,15,16,10,14,18,8,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step175230 : Forces 17 181 19 [1,3,0,12,15,16,10,14,0,8,9,18,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step175231 : Forces 17 181 19 [1,3,0,12,15,16,10,14,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step165810 : Forces 17 181 18 [1,3,0,12,15,16,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175229⟩, True.intro⟩, True.intro⟩, step175230⟩, step175231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142849 : Forces 17 181 17 [1,3,0,12,15,16,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165810
  decide +kernel

theorem step142850 : Forces 17 181 17 [1,3,0,12,15,0,10,14,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142851 : Forces 17 181 17 [1,3,0,12,15,0,10,14,0,8,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0d6106ac835464c4a05a4e548314418834618830c2),(208,p 0x10a0d6106ac735464b4a05a4e4c831439882c518828c2),(417,p 0x1ad6894a4318c1c318818c2),(1875,p 0x12948631818c6)] ?_
  decide +kernel

theorem step142852 : Forces 17 181 17 [1,3,0,12,15,0,10,14,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112883 : Forces 17 181 16 [1,3,0,12,15,0,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142848⟩, True.intro⟩, True.intro⟩, step142849⟩, True.intro⟩, True.intro⟩, step142850⟩, True.intro⟩, True.intro⟩, step142851⟩, step142852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142853 : Forces 17 181 17 [1,3,0,12,0,15,10,14,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step142854 : Forces 17 181 17 [1,3,16,12,0,15,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step175232 : Forces 17 181 19 [1,3,0,12,16,15,10,14,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175233 : Forces 17 181 19 [1,3,18,12,16,15,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step175234 : Forces 17 181 19 [1,3,0,12,16,15,10,14,18,8,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x861418b20c50c624631034618830c2),(1111,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step175235 : Forces 17 181 19 [1,3,0,12,16,15,10,14,0,8,9,18,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d5906a8c98940b49c524c3c618830c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step175236 : Forces 17 181 19 [1,3,0,12,16,15,10,14,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step165811 : Forces 17 181 18 [1,3,0,12,16,15,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175234⟩, True.intro⟩, True.intro⟩, step175235⟩, step175236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142855 : Forces 17 181 17 [1,3,0,12,16,15,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165811
  decide +kernel

theorem step142856 : Forces 17 181 17 [1,3,0,12,0,15,10,14,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142857 : Forces 17 181 17 [1,3,0,12,0,15,10,14,0,8,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step142858 : Forces 17 181 17 [1,3,0,12,0,15,10,14,0,8,9,0,16,6,5,2] [] Required := by
  refine priced 9997 [(312,p 0x85062c831464c4a05a4e292626414834618830c2),(313,p 0x3a6316318a2e525025271e314824418820c2),(625,p 0xd98c59525281a294824318818c2),(625,p 0xc98c59525281a29481c318818c2)] ?_
  decide +kernel

theorem step112884 : Forces 17 181 16 [1,3,0,12,0,15,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142854⟩, True.intro⟩, step142855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142856⟩, True.intro⟩, True.intro⟩, step142857⟩, step142858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112885 : Forces 17 181 16 [1,3,0,12,0,0,10,14,15,8,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step112886 : Forces 17 181 16 [1,3,0,12,0,0,10,14,0,8,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step112887 : Forces 17 181 16 [1,3,0,12,0,0,10,14,0,8,9,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(625,p 0xd98c58c628b94940949c89e294824418820c2),(833,p 0xc98c58a4a479629481c318818c2),(1458,p 0x1a294a)] ?_
  decide +kernel

theorem step89990 : Forces 17 181 15 [1,3,0,12,0,0,10,14,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112882⟩, True.intro⟩, step112883⟩, step112884⟩, True.intro⟩, True.intro⟩, step112885⟩, True.intro⟩, True.intro⟩, step112886⟩, step112887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112888 : Forces 17 181 16 [1,3,0,12,0,0,10,0,14,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step112889 : Forces 17 181 16 [1,3,15,12,0,0,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step142859 : Forces 17 181 17 [1,3,0,12,15,0,10,0,14,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step142860 : Forces 17 181 17 [1,3,16,12,15,0,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step142861 : Forces 17 181 17 [1,3,0,12,15,16,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step142862 : Forces 17 181 17 [1,3,0,12,15,0,10,16,14,8,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x4309ec58d62863124c831439882c518828c2),(1111,p 0x10b66316318a22398a24418820c2),(1112,p 0xc630318c)] ?_
  decide +kernel

theorem step142863 : Forces 17 181 17 [1,3,0,12,15,0,10,0,14,8,9,16,0,6,5,2] [] Required := by
  refine priced 10006 [(313,p 0x8506b07b5635aa2e5a0e4c831439882c518828c2),(625,p 0x42835839ab2e520e44731439882c518828c2),(1562,p 0x10840631818c6)] ?_
  decide +kernel

theorem step142864 : Forces 17 181 17 [1,3,0,12,15,0,10,0,14,8,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112890 : Forces 17 181 16 [1,3,0,12,15,0,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142860⟩, True.intro⟩, True.intro⟩, step142861⟩, True.intro⟩, step142862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142863⟩, step142864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142865 : Forces 17 181 17 [1,3,0,12,0,15,10,0,14,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step142866 : Forces 17 181 17 [1,3,16,12,0,15,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step142867 : Forces 17 181 17 [1,3,0,12,16,15,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step142868 : Forces 17 181 17 [1,3,0,12,0,15,10,16,14,8,9,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x430a0c58e628631231882239482c518828c2),(641,p 0x10b66316318a1e294824418820c2),(513,p 0xc630294a)] ?_
  decide +kernel

theorem step142869 : Forces 17 181 17 [1,3,0,12,0,15,10,0,14,8,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step142870 : Forces 17 181 17 [1,3,0,12,0,15,10,0,14,8,9,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step112891 : Forces 17 181 16 [1,3,0,12,0,15,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142866⟩, True.intro⟩, step142867⟩, True.intro⟩, True.intro⟩, step142868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142869⟩, step142870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112892 : Forces 17 181 16 [1,3,0,12,0,0,10,15,14,8,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step112893 : Forces 17 181 16 [1,3,0,12,0,0,10,0,14,8,9,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b545ca41c99e39482c518828c2),(2,p 0x421034529418c6)] ?_
  decide +kernel

theorem step112894 : Forces 17 181 16 [1,3,0,12,0,0,10,0,14,8,9,0,15,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x109cc58d62863125ca41c89e39482c518828c2),(666,p 0x6cc62c631454941c89e294824418820c2),(1334,p 0x1a294a)] ?_
  decide +kernel

theorem step89991 : Forces 17 181 15 [1,3,0,12,0,0,10,0,14,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112889⟩, True.intro⟩, step112890⟩, step112891⟩, True.intro⟩, step112892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112893⟩, step112894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89992 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,8,9,14,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x42835841ab20d51964b41caa2394834618830c2),(1,p 0x1ad69321081a294a1c318818c2),(6,p 0x26421034529418c6)] ?_
  decide +kernel

theorem step89993 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,8,9,0,14,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x21418b1cc5195cb41c9a239482c518828c2),(476,p 0x1d318b18c51754941c89e314824418820c2),(953,p 0x18c61544841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71627 : Forces 17 181 14 [1,3,0,12,0,0,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89987⟩, True.intro⟩, step89988⟩, step89989⟩, True.intro⟩, step89990⟩, step89991⟩, True.intro⟩, True.intro⟩, step89992⟩, step89993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53434 : Forces 17 181 13 [1,3,0,12,0,0,10,0,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71627
  decide +kernel

end Pure17L181
