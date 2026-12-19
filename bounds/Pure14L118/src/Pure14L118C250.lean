import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7283 : Forces 14 118 9 [1,3,0,0,0,6,5,0,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step7284 : Forces 14 118 9 [1,3,8,0,0,6,5,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step7285 : Forces 14 118 9 [1,3,0,8,0,6,5,0,0,0,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step7286 : Forces 14 118 9 [1,3,0,0,8,6,5,0,0,0,0,7,2] [] Required := by
  refine priced 10001 [(89,p 0xdb6db65a0e29061482913c718838c2),(59,p 0xdb6dae520e29061282913c718838c2),(503,p 0xdb6daa520e250612828f34518828c2),(89,p 0xdb6aa6420e210610828d24318818c2),(325,p 0x6d7553210710830b1c318818c2),(473,p 0x36baa890838b1c318818c2)] ?_
  decide +kernel

theorem step7287 : Forces 14 118 9 [1,3,0,0,0,6,5,8,0,0,0,7,2] [] Required := by
  refine priced 9999 [(183,p 0xdb6b94940a49c524c44d24418820c2),(639,p 0xdb6a94940949c4a4c44d24418820c2),(228,p 0xdb2a94940949c4a4c44d24418820c2),(92,p 0x6d954a4a04a4e44d24418820c2),(456,p 0x6d954a4a04a4e3cd24418820c2),(91,p 0x36caa4a503cd1c318818c2),(137,p 0x1b5c94a479218c6)] ?_
  decide +kernel

theorem step28505 : Forces 14 118 11 [1,3,0,0,0,6,5,0,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step28506 : Forces 14 118 11 [1,3,10,0,0,6,5,0,8,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step91873 : Forces 14 118 13 [1,3,0,10,0,6,5,0,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step135427 : Forces 14 118 14 [1,3,12,10,0,6,5,0,8,0,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step135428 : Forces 14 118 14 [1,3,12,10,13,6,5,0,8,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step135429 : Forces 14 118 14 [1,3,12,10,0,6,5,13,8,0,0,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step162062 : Forces 14 118 15 [1,3,12,10,0,6,5,0,8,13,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162063 : Forces 14 118 15 [1,3,12,10,14,6,5,0,8,13,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step162064 : Forces 14 118 15 [1,3,12,10,0,6,5,14,8,13,0,7,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step162065 : Forces 14 118 15 [1,3,12,10,0,6,5,0,8,13,14,7,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step135430 : Forces 14 118 14 [1,3,12,10,0,6,5,0,8,13,0,7,2] [] Required := by
  refine splitGap ?_ step162062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162063⟩, True.intro⟩, True.intro⟩, step162064⟩, True.intro⟩, True.intro⟩, step162065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135431 : Forces 14 118 14 [1,3,12,10,0,6,5,0,8,0,13,7,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step91874 : Forces 14 118 13 [1,3,12,10,0,6,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step135427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135428⟩, True.intro⟩, True.intro⟩, step135429⟩, True.intro⟩, step135430⟩, step135431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91875 : Forces 14 118 13 [1,3,0,10,12,6,5,0,8,0,0,7,2] [] Required := by
  refine priced 9997 [(149,p 0x36d9aa49729071483094144a083c718838c2),(448,p 0x36d9aa49729071483094144a083c618830c2),(149,p 0x36d9aa495290712830941442083c618830c2)] ?_
  decide +kernel

theorem step91876 : Forces 14 118 13 [1,3,0,10,0,6,5,12,8,0,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0xdb65a92294822394824418820c2),(417,p 0xdb6529229481e314824418820c2),(417,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step135432 : Forces 14 118 14 [1,3,0,10,0,6,5,0,8,12,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162066 : Forces 14 118 15 [1,3,13,10,0,6,5,0,8,12,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162067 : Forces 14 118 15 [1,3,13,10,14,6,5,0,8,12,0,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step162068 : Forces 14 118 15 [1,3,13,10,0,6,5,14,8,12,0,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step162069 : Forces 14 118 15 [1,3,13,10,0,6,5,0,8,12,14,7,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step135433 : Forces 14 118 14 [1,3,13,10,0,6,5,0,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step162066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162067⟩, True.intro⟩, True.intro⟩, step162068⟩, True.intro⟩, True.intro⟩, step162069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135434 : Forces 14 118 14 [1,3,0,10,13,6,5,0,8,12,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step135435 : Forces 14 118 14 [1,3,0,10,0,6,5,13,8,12,0,7,2] [] Required := by
  refine priced 9997 [(185,p 0x6cd5a86ad22d6826414834618830c2),(371,p 0x366ad42d6922394824418820c2),(925,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step135436 : Forces 14 118 14 [1,3,0,10,0,6,5,0,8,12,13,7,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step91877 : Forces 14 118 13 [1,3,0,10,0,6,5,0,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step135432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135433⟩, True.intro⟩, step135434⟩, True.intro⟩, True.intro⟩, step135435⟩, True.intro⟩, True.intro⟩, step135436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91878 : Forces 14 118 13 [1,3,0,10,0,6,5,0,8,0,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step52662 : Forces 14 118 12 [1,3,0,10,0,6,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step91873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91874⟩, True.intro⟩, step91875⟩, True.intro⟩, True.intro⟩, step91876⟩, True.intro⟩, step91877⟩, step91878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28507 : Forces 14 118 11 [1,3,0,10,0,6,5,0,8,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step52662
  decide +kernel

theorem step91879 : Forces 14 118 13 [1,3,0,0,10,6,5,0,8,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step91880 : Forces 14 118 13 [1,3,12,0,10,6,5,0,8,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step91881 : Forces 14 118 13 [1,3,0,12,10,6,5,0,8,0,0,7,2] [] Required := by
  refine priced 9997 [(149,p 0x36d9aa49729071483094144a083c718838c2),(448,p 0x36d9aa49729071483094144a083c618830c2),(149,p 0x36d9aa495290712830941442083c618830c2)] ?_
  decide +kernel

theorem step91882 : Forces 14 118 13 [1,3,0,0,10,6,5,12,8,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xdb65a92294814a38f2c418820c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step135437 : Forces 14 118 14 [1,3,0,0,10,6,5,0,8,12,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step135438 : Forces 14 118 14 [1,3,13,0,10,6,5,0,8,12,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step135439 : Forces 14 118 14 [1,3,0,13,10,6,5,0,8,12,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step135440 : Forces 14 118 14 [1,3,0,0,10,6,5,13,8,12,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step135441 : Forces 14 118 14 [1,3,0,0,10,6,5,0,8,12,13,7,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step91883 : Forces 14 118 13 [1,3,0,0,10,6,5,0,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step135437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135438⟩, step135439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135440⟩, True.intro⟩, True.intro⟩, step135441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91884 : Forces 14 118 13 [1,3,0,0,10,6,5,0,8,0,12,7,2] [] Required := by
  refine collision 4 7 10 13 21 ?_
  decide +kernel

theorem step52663 : Forces 14 118 12 [1,3,0,0,10,6,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step91879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91880⟩, step91881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91882⟩, True.intro⟩, step91883⟩, step91884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28508 : Forces 14 118 11 [1,3,0,0,10,6,5,0,8,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step52663
  decide +kernel

theorem step28509 : Forces 14 118 11 [1,3,0,0,0,6,5,10,8,0,0,7,2] [] Required := by
  refine priced 10002 [(1111,p 0x1b6cb524529044d24418820c2),(556,p 0x1b5ca524529044d24418820c2)] ?_
  decide +kernel

theorem step91885 : Forces 14 118 13 [1,3,0,0,0,6,5,0,8,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step135442 : Forces 14 118 14 [1,3,12,0,0,6,5,0,8,10,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step162070 : Forces 14 118 15 [1,3,12,13,0,6,5,0,8,10,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162071 : Forces 14 118 15 [1,3,12,13,14,6,5,0,8,10,0,7,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step162072 : Forces 14 118 15 [1,3,12,13,0,6,5,14,8,10,0,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step185074 : Forces 14 118 18 [1,3,12,13,0,6,5,0,8,10,14,7,2] [17] Required := by
  refine priced 58 [(4,p 0x1729071283111ca40c51852882942),(2,p 0x2a4a0e21061e3148),(2,p 0x4c841c314a)] ?_
  decide +kernel

theorem step185075 : Forces 14 118 18 [1,3,12,13,17,6,5,0,8,10,14,7,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step185076 : Forces 14 118 18 [1,3,12,13,0,6,5,17,8,10,14,7,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step181115 : Forces 14 118 17 [1,3,12,13,0,6,5,0,8,10,14,7,2] [] Required := by
  refine splitGap ?_ step185074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185075⟩, True.intro⟩, True.intro⟩, step185076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174285 : Forces 14 118 16 [1,3,12,13,0,6,5,0,8,10,14,7,2] [] Required := by
  refine advance 0 3 ?_ step181115
  decide +kernel

theorem step162073 : Forces 14 118 15 [1,3,12,13,0,6,5,0,8,10,14,7,2] [] Required := by
  refine advance 1 3 ?_ step174285
  decide +kernel

theorem step135443 : Forces 14 118 14 [1,3,12,13,0,6,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step162070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162071⟩, True.intro⟩, True.intro⟩, step162072⟩, True.intro⟩, True.intro⟩, step162073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135444 : Forces 14 118 14 [1,3,12,0,13,6,5,0,8,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step135445 : Forces 14 118 14 [1,3,12,0,0,6,5,13,8,10,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step162074 : Forces 14 118 15 [1,3,12,0,0,6,5,0,8,10,13,7,2] [14] Required := by
  refine priced 58 [(4,p 0x2e520e25062278c41852082902),(2,p 0x2a4a0e21061e68841842082102),(2,p 0x1321071a2108)] ?_
  decide +kernel

theorem step162075 : Forces 14 118 15 [1,3,12,14,0,6,5,0,8,10,13,7,2] [] Required := by
  refine collision 0 4 9 12 30 ?_
  decide +kernel

theorem step162076 : Forces 14 118 15 [1,3,12,0,14,6,5,0,8,10,13,7,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step162077 : Forces 14 118 15 [1,3,12,0,0,6,5,14,8,10,13,7,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step135446 : Forces 14 118 14 [1,3,12,0,0,6,5,0,8,10,13,7,2] [] Required := by
  refine splitGap ?_ step162074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162075⟩, step162076⟩, True.intro⟩, True.intro⟩, step162077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91886 : Forces 14 118 13 [1,3,12,0,0,6,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step135442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135443⟩, step135444⟩, True.intro⟩, True.intro⟩, step135445⟩, True.intro⟩, True.intro⟩, step135446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135447 : Forces 14 118 14 [1,3,0,12,0,6,5,0,8,10,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162078 : Forces 14 118 15 [1,3,13,12,0,6,5,0,8,10,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162079 : Forces 14 118 15 [1,3,13,12,14,6,5,0,8,10,0,7,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step162080 : Forces 14 118 15 [1,3,13,12,0,6,5,14,8,10,0,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step174286 : Forces 14 118 16 [1,3,13,12,0,6,5,0,8,10,14,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1729071283111ca40c51852882942),(2,p 0x2a4a0e21061e3148),(2,p 0x4c841c314a)] ?_
  decide +kernel

theorem step174287 : Forces 14 118 16 [1,3,13,12,15,6,5,0,8,10,14,7,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step174288 : Forces 14 118 16 [1,3,13,12,0,6,5,15,8,10,14,7,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step162081 : Forces 14 118 15 [1,3,13,12,0,6,5,0,8,10,14,7,2] [] Required := by
  refine splitGap ?_ step174286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174287⟩, True.intro⟩, True.intro⟩, step174288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135448 : Forces 14 118 14 [1,3,13,12,0,6,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step162078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162079⟩, True.intro⟩, True.intro⟩, step162080⟩, True.intro⟩, True.intro⟩, step162081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135449 : Forces 14 118 14 [1,3,0,12,13,6,5,0,8,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a34518828c2)] ?_
  decide +kernel

theorem step135450 : Forces 14 118 14 [1,3,0,12,0,6,5,13,8,10,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step135451 : Forces 14 118 14 [1,3,0,12,0,6,5,0,8,10,13,7,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91887 : Forces 14 118 13 [1,3,0,12,0,6,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step135447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135448⟩, True.intro⟩, step135449⟩, True.intro⟩, True.intro⟩, step135450⟩, True.intro⟩, True.intro⟩, step135451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91888 : Forces 14 118 13 [1,3,0,0,12,6,5,0,8,10,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step91889 : Forces 14 118 13 [1,3,0,0,0,6,5,12,8,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step91890 : Forces 14 118 13 [1,3,0,0,0,6,5,0,8,10,12,7,2] [] Required := by
  refine priced 9999 [(690,p 0x54941c4a0c3cf2c418820c2),(689,p 0x54941c4a0c3cd24418820c2),(345,p 0x42103491c318818c2)] ?_
  decide +kernel

theorem step52664 : Forces 14 118 12 [1,3,0,0,0,6,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step91885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91886⟩, step91887⟩, step91888⟩, True.intro⟩, True.intro⟩, step91889⟩, True.intro⟩, True.intro⟩, step91890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28510 : Forces 14 118 11 [1,3,0,0,0,6,5,0,8,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step52664
  decide +kernel

theorem step91891 : Forces 14 118 13 [1,3,0,0,0,6,5,0,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step91892 : Forces 14 118 13 [1,3,12,0,0,6,5,0,8,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step91893 : Forces 14 118 13 [1,3,0,12,0,6,5,0,8,0,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step135452 : Forces 14 118 14 [1,3,0,0,12,6,5,0,8,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step135453 : Forces 14 118 14 [1,3,13,0,12,6,5,0,8,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162082 : Forces 14 118 15 [1,3,0,13,12,6,5,0,8,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162083 : Forces 14 118 15 [1,3,14,13,12,6,5,0,8,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162084 : Forces 14 118 15 [1,3,0,13,12,6,5,14,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162085 : Forces 14 118 15 [1,3,0,13,12,6,5,0,8,14,10,7,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step135454 : Forces 14 118 14 [1,3,0,13,12,6,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step162082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162084⟩, True.intro⟩, step162085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135455 : Forces 14 118 14 [1,3,0,0,12,6,5,13,8,0,10,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step135456 : Forces 14 118 14 [1,3,0,0,12,6,5,0,8,13,10,7,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step91894 : Forces 14 118 13 [1,3,0,0,12,6,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step135452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135453⟩, step135454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135455⟩, True.intro⟩, step135456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91895 : Forces 14 118 13 [1,3,0,0,0,6,5,12,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step91896 : Forces 14 118 13 [1,3,0,0,0,6,5,0,8,12,10,7,2] [] Required := by
  refine priced 9999 [(690,p 0x54941c4a0c3cf2c418820c2),(689,p 0x54941c4a0c3cd24418820c2),(345,p 0x42103491c318818c2)] ?_
  decide +kernel

theorem step52665 : Forces 14 118 12 [1,3,0,0,0,6,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step91891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91892⟩, step91893⟩, step91894⟩, True.intro⟩, True.intro⟩, step91895⟩, True.intro⟩, step91896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28511 : Forces 14 118 11 [1,3,0,0,0,6,5,0,8,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step52665
  decide +kernel

theorem step15108 : Forces 14 118 10 [1,3,0,0,0,6,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step28505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28506⟩, step28507⟩, step28508⟩, True.intro⟩, True.intro⟩, step28509⟩, True.intro⟩, step28510⟩, step28511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7288 : Forces 14 118 9 [1,3,0,0,0,6,5,0,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15108
  decide +kernel

theorem step28512 : Forces 14 118 11 [1,3,0,0,0,6,5,0,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step28513 : Forces 14 118 11 [1,3,10,0,0,6,5,0,0,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step91897 : Forces 14 118 13 [1,3,0,10,0,6,5,0,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91898 : Forces 14 118 13 [1,3,12,10,0,6,5,0,0,8,0,7,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071483111ca40e51862883142),(513,p 0x6cd5a8aaa4a0e21061e3148),(128,p 0x6cd5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step91899 : Forces 14 118 13 [1,3,0,10,12,6,5,0,0,8,0,7,2] [] Required := by
  refine priced 10002 [(439,p 0x366ad46d72907148309414420834618830c2),(87,p 0x1b356a32a948389418420a24418820c2),(702,p 0xd9ab5174c941c420c24418820c2)] ?_
  decide +kernel

theorem step91900 : Forces 14 118 13 [1,3,0,10,0,6,5,12,0,8,0,7,2] [] Required := by
  refine priced 10002 [(149,p 0x366ad46cb4a0524e29262641483c618830c2),(448,p 0x366ad45ca4a0524e252622394824418820c2),(896,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step135457 : Forces 14 118 14 [1,3,0,10,0,6,5,0,12,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162086 : Forces 14 118 15 [1,3,13,10,0,6,5,0,12,8,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162087 : Forces 14 118 15 [1,3,13,10,14,6,5,0,12,8,0,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step162088 : Forces 14 118 15 [1,3,13,10,0,6,5,14,12,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 26 ?_
  decide +kernel

theorem step162089 : Forces 14 118 15 [1,3,13,10,0,6,5,0,12,8,14,7,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step135458 : Forces 14 118 14 [1,3,13,10,0,6,5,0,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step162086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162087⟩, True.intro⟩, True.intro⟩, step162088⟩, True.intro⟩, True.intro⟩, step162089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135459 : Forces 14 118 14 [1,3,0,10,13,6,5,0,12,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a34518828c2)] ?_
  decide +kernel

theorem step135460 : Forces 14 118 14 [1,3,0,10,0,6,5,13,12,8,0,7,2] [] Required := by
  refine priced 9997 [(185,p 0x6cd5a86ad22d6826414834618830c2),(371,p 0x366ad42d6922394824418820c2),(925,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step135461 : Forces 14 118 14 [1,3,0,10,0,6,5,0,12,8,13,7,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step91901 : Forces 14 118 13 [1,3,0,10,0,6,5,0,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step135457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135458⟩, True.intro⟩, step135459⟩, True.intro⟩, True.intro⟩, step135460⟩, True.intro⟩, True.intro⟩, step135461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91902 : Forces 14 118 13 [1,3,0,10,0,6,5,0,0,8,12,7,2] [] Required := by
  refine priced 25 [(1,p 0xdaa520e25062239482c418820c2),(1,p 0xbaa4a0e21061e394824418820c2),(1,p 0xba64a0e21061e394824418820c2),(1,p 0xaa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52666 : Forces 14 118 12 [1,3,0,10,0,6,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step91897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91898⟩, True.intro⟩, step91899⟩, True.intro⟩, True.intro⟩, step91900⟩, step91901⟩, True.intro⟩, step91902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28514 : Forces 14 118 11 [1,3,0,10,0,6,5,0,0,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step52666
  decide +kernel

theorem step91903 : Forces 14 118 13 [1,3,0,0,10,6,5,0,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step91904 : Forces 14 118 13 [1,3,12,0,10,6,5,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step91905 : Forces 14 118 13 [1,3,0,12,10,6,5,0,0,8,0,7,2] [] Required := by
  refine priced 10002 [(439,p 0x366ad46d72907148309414420834618830c2),(87,p 0x1b356a32a948389418420a24418820c2),(702,p 0xd9ab5174c941c420c24418820c2)] ?_
  decide +kernel

theorem step91906 : Forces 14 118 13 [1,3,0,0,10,6,5,12,0,8,0,7,2] [] Required := by
  refine priced 10003 [(290,p 0x366ad46cb4a0524e29261292913c718838c2),(435,p 0x1b356a2e5250292712930f24418820c2),(724,p 0x6cb5a8a92940b1c318818c2),(290,p 0x1b2d6a14948b1c318818c2)] ?_
  decide +kernel

theorem step135462 : Forces 14 118 14 [1,3,0,0,10,6,5,0,12,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step135463 : Forces 14 118 14 [1,3,13,0,10,6,5,0,12,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step135464 : Forces 14 118 14 [1,3,0,13,10,6,5,0,12,8,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step135465 : Forces 14 118 14 [1,3,0,0,10,6,5,13,12,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step135466 : Forces 14 118 14 [1,3,0,0,10,6,5,0,12,8,13,7,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step91907 : Forces 14 118 13 [1,3,0,0,10,6,5,0,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step135462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135463⟩, step135464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135465⟩, True.intro⟩, True.intro⟩, step135466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91908 : Forces 14 118 13 [1,3,0,0,10,6,5,0,0,8,12,7,2] [] Required := by
  refine collision 4 7 10 13 21 ?_
  decide +kernel

theorem step52667 : Forces 14 118 12 [1,3,0,0,10,6,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step91903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91904⟩, step91905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91906⟩, step91907⟩, True.intro⟩, step91908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28515 : Forces 14 118 11 [1,3,0,0,10,6,5,0,0,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step52667
  decide +kernel

theorem step28516 : Forces 14 118 11 [1,3,0,0,0,6,5,10,0,8,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step91909 : Forces 14 118 13 [1,3,0,0,0,6,5,0,10,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step135467 : Forces 14 118 14 [1,3,12,0,0,6,5,0,10,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step162090 : Forces 14 118 15 [1,3,12,13,0,6,5,0,10,8,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162091 : Forces 14 118 15 [1,3,12,13,14,6,5,0,10,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step162092 : Forces 14 118 15 [1,3,12,13,0,6,5,14,10,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step162093 : Forces 14 118 15 [1,3,12,13,0,6,5,0,10,8,14,7,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step135468 : Forces 14 118 14 [1,3,12,13,0,6,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step162090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162091⟩, True.intro⟩, True.intro⟩, step162092⟩, True.intro⟩, True.intro⟩, step162093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135469 : Forces 14 118 14 [1,3,12,0,13,6,5,0,10,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step135470 : Forces 14 118 14 [1,3,12,0,0,6,5,13,10,8,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step135471 : Forces 14 118 14 [1,3,12,0,0,6,5,0,10,8,13,7,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e25061e68841842082102),(1,p 0x21081a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step91910 : Forces 14 118 13 [1,3,12,0,0,6,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step135467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135468⟩, step135469⟩, True.intro⟩, True.intro⟩, step135470⟩, True.intro⟩, True.intro⟩, step135471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135472 : Forces 14 118 14 [1,3,0,12,0,6,5,0,10,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162094 : Forces 14 118 15 [1,3,13,12,0,6,5,0,10,8,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162095 : Forces 14 118 15 [1,3,13,12,14,6,5,0,10,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step162096 : Forces 14 118 15 [1,3,13,12,0,6,5,14,10,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step162097 : Forces 14 118 15 [1,3,13,12,0,6,5,0,10,8,14,7,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step135473 : Forces 14 118 14 [1,3,13,12,0,6,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step162094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162095⟩, True.intro⟩, True.intro⟩, step162096⟩, True.intro⟩, True.intro⟩, step162097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135474 : Forces 14 118 14 [1,3,0,12,13,6,5,0,10,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a34518828c2)] ?_
  decide +kernel

theorem step135475 : Forces 14 118 14 [1,3,0,12,0,6,5,13,10,8,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step135476 : Forces 14 118 14 [1,3,0,12,0,6,5,0,10,8,13,7,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91911 : Forces 14 118 13 [1,3,0,12,0,6,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step135472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135473⟩, True.intro⟩, step135474⟩, True.intro⟩, True.intro⟩, step135475⟩, True.intro⟩, True.intro⟩, step135476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91912 : Forces 14 118 13 [1,3,0,0,12,6,5,0,10,8,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step91913 : Forces 14 118 13 [1,3,0,0,0,6,5,12,10,8,0,7,2] [] Required := by
  refine priced 10001 [(575,p 0x6cd5a86ad24cf2c518828c2),(230,p 0x6cd5a85ad23cd2c418820c2),(344,p 0x366ad43cb24418820c2),(115,p 0x366ad43cb24418818c2),(115,p 0x365ad43cb24418818c2)] ?_
  decide +kernel

theorem step91914 : Forces 14 118 13 [1,3,0,0,0,6,5,0,10,8,12,7,2] [] Required := by
  refine priced 9999 [(690,p 0x54941c4a0c3cf2c418820c2),(689,p 0x54941c4a0c3cd24418820c2),(345,p 0x42103491c318818c2)] ?_
  decide +kernel

theorem step52668 : Forces 14 118 12 [1,3,0,0,0,6,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step91909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91910⟩, step91911⟩, step91912⟩, True.intro⟩, True.intro⟩, step91913⟩, True.intro⟩, True.intro⟩, step91914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28517 : Forces 14 118 11 [1,3,0,0,0,6,5,0,10,8,0,7,2] [] Required := by
  refine advance 5 7 ?_ step52668
  decide +kernel

theorem step28518 : Forces 14 118 11 [1,3,0,0,0,6,5,0,0,8,10,7,2] [] Required := by
  refine priced 10001 [(244,p 0x1b5ca41c520c44f24418820c2),(244,p 0x1754941c420c3cd24418820c2),(894,p 0x174c841c420c3cd24418820c2),(244,p 0x174c841c420c3cd1c318818c2),(81,p 0x154c841c420c3cd1c318818c2),(244,p 0x154c841c420c3cb1c318818c2),(82,p 0x4a52)] ?_
  decide +kernel

theorem step15109 : Forces 14 118 10 [1,3,0,0,0,6,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step28512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28513⟩, step28514⟩, step28515⟩, True.intro⟩, True.intro⟩, step28516⟩, step28517⟩, True.intro⟩, step28518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7289 : Forces 14 118 9 [1,3,0,0,0,6,5,0,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15109
  decide +kernel

theorem step7290 : Forces 14 118 9 [1,3,0,0,0,6,5,0,0,0,8,7,2] [] Required := by
  refine priced 10002 [(476,p 0x6d74c941c4a0c44f24418820c2),(953,p 0x6d74c941c420c3cd24418820c2),(476,p 0x5d54c841c420c3cb1c318818c2),(952,p 0x4a52)] ?_
  decide +kernel

theorem step3173 : Forces 14 118 8 [1,3,0,0,0,6,5,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step7283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7284⟩, step7285⟩, step7286⟩, True.intro⟩, True.intro⟩, step7287⟩, step7288⟩, step7289⟩, step7290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3174 : Forces 14 118 8 [1,3,0,0,0,0,5,6,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d2814939344f34518828c2),(2,p 0x6db6d529281293913cd24418820c2),(2,p 0x36daa992940f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3175 : Forces 14 118 8 [1,3,7,0,0,0,5,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step7291 : Forces 14 118 9 [1,3,0,7,0,0,5,6,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96940a49c9a2394834518828c2),(2,p 0x36db6a94940949c89e314824418820c2),(2,p 0x6db55325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7292 : Forces 14 118 9 [1,3,8,7,0,0,5,6,0,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step7293 : Forces 14 118 9 [1,3,0,7,8,0,5,6,0,0,0,0,2] [] Required := by
  refine priced 10002 [(170,p 0x1b6db6cb4a0524e4c8314418834518828c2),(625,p 0x1b6db6cb4a0524e4c8314398834518828c2),(171,p 0x1b6db54a4a04a4e4c831439882c518828c2),(57,p 0x1b6d95494a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step7294 : Forces 14 118 9 [1,3,0,7,0,8,5,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(122,p 0x1b6db6cb4a0524e292622414834518828c2),(488,p 0x1b6db5ca4a04a4e252622394824418820c2),(244,p 0x1b6db54a4a04a4e25261e394824418820c2),(487,p 0xdb6daa525025271e314824418820c2),(244,p 0xdb6baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step7295 : Forces 14 118 9 [1,3,0,7,0,0,5,6,8,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x1b6db354916a40b51c9a641482c518828c2),(606,p 0x1b6db354916a40a51c9a641482c518828c2),(76,p 0x1b6db354916a40a51c9a239482c518828c2),(530,p 0x6db5ca524896294824418820c2),(227,p 0x6cb5ac318c)] ?_
  decide +kernel

theorem step7296 : Forces 14 118 9 [1,3,0,7,0,0,5,6,0,8,0,0,2] [] Required := by
  refine priced 10002 [(142,p 0x1b6cd5a8d9a940b49caa241482c518828c2),(158,p 0x1b6cd5a8b96940a49caa239482c518828c2),(348,p 0x1b6cd5a8b96940a49c8a239482c518828c2),(31,p 0x1b6cd5a8a94940a49c89e314824418820c2),(632,p 0x1b6cd5a8a94940949c89e314824418820c2),(32,p 0x1b6cb5a8a94940949c896294824418820c2)] ?_
  decide +kernel

theorem step7297 : Forces 14 118 9 [1,3,0,7,0,0,5,6,0,0,8,0,2] [] Required := by
  refine priced 10001 [(167,p 0x1b358b36d96940b49c9a241482c518828c2),(500,p 0x1b358b36c96940a49c9a241482c518828c2),(333,p 0x1b358b36a94940949c89e314824418820c2),(333,p 0x1b358b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step15110 : Forces 14 118 10 [1,3,0,7,0,0,5,6,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step15111 : Forces 14 118 10 [1,3,9,7,0,0,5,6,0,0,0,8,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4d11ca40a51852882942),(715,p 0xdb2a92940949c89e2948)] ?_
  decide +kernel

theorem step15112 : Forces 14 118 10 [1,3,0,7,9,0,5,6,0,0,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(371,p 0x6db6ca4a04a4e4c831439882c518828c2),(370,p 0x6db5ca4a04a4e44831439882c518828c2),(370,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step15113 : Forces 14 118 10 [1,3,0,7,0,9,5,6,0,0,0,8,2] [] Required := by
  refine priced 10002 [(521,p 0x6db5ca4a0524e252622394824418820c2),(312,p 0x6db54a4a04a4e252622394824418820c2),(105,p 0x6db54a4a04a4e25261e314824418820c2),(312,p 0x36daa525025271e314824418820c2),(104,p 0x36caa525025271e314824418820c2),(313,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step15114 : Forces 14 118 10 [1,3,0,7,0,0,5,6,9,0,0,8,2] [] Required := by
  refine priced 9999 [(769,p 0x6db354916a40a51c9a241482c518828c2),(513,p 0x1b5ca52489a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step15115 : Forces 14 118 10 [1,3,0,7,0,0,5,6,0,9,0,8,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8d96940b49c9a241482c518828c2),(271,p 0x6cd5a8b94940a49c9a239482c518828c2),(270,p 0x6cd5a8b94940a49c89e31482c418820c2),(540,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step91915 : Forces 14 118 13 [1,3,0,7,0,0,5,6,0,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step91916 : Forces 14 118 13 [1,3,12,7,0,0,5,6,0,0,9,8,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step91917 : Forces 14 118 13 [1,3,0,7,12,0,5,6,0,0,9,8,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step91918 : Forces 14 118 13 [1,3,0,7,0,12,5,6,0,0,9,8,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step135477 : Forces 14 118 14 [1,3,0,7,0,0,5,6,12,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step135478 : Forces 14 118 14 [1,3,13,7,0,0,5,6,12,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135479 : Forces 14 118 14 [1,3,0,7,13,0,5,6,12,0,9,8,2] [] Required := by
  refine priced 9 [(1,p 0xd96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step135480 : Forces 14 118 14 [1,3,0,7,0,13,5,6,12,0,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135481 : Forces 14 118 14 [1,3,0,7,0,0,5,6,12,13,9,8,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step91919 : Forces 14 118 13 [1,3,0,7,0,0,5,6,12,0,9,8,2] [] Required := by
  refine splitGap ?_ step135477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135478⟩, True.intro⟩, step135479⟩, step135480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91920 : Forces 14 118 13 [1,3,0,7,0,0,5,6,0,12,9,8,2] [] Required := by
  refine priced 10000 [(667,p 0xc96940a49c9a239482c518828c2),(666,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step52669 : Forces 14 118 12 [1,3,0,7,0,0,5,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step91915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91916⟩, True.intro⟩, step91917⟩, step91918⟩, True.intro⟩, True.intro⟩, step91919⟩, step91920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28519 : Forces 14 118 11 [1,3,0,7,0,0,5,6,0,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step52669
  decide +kernel

theorem step15116 : Forces 14 118 10 [1,3,0,7,0,0,5,6,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step28519
  decide +kernel

theorem step7298 : Forces 14 118 9 [1,3,0,7,0,0,5,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step15110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15111⟩, True.intro⟩, step15112⟩, step15113⟩, True.intro⟩, True.intro⟩, step15114⟩, step15115⟩, step15116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3176 : Forces 14 118 8 [1,3,0,7,0,0,5,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7292⟩, True.intro⟩, step7293⟩, step7294⟩, True.intro⟩, True.intro⟩, step7295⟩, step7296⟩, step7297⟩, step7298⟩, True.intro⟩
  decide +kernel

end Pure14L118
