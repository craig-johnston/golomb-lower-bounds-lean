import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36709 : Forces 14 118 11 [1,4,0,0,0,7,9,0,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step69631 : Forces 14 118 12 [1,4,10,0,0,7,9,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step69632 : Forces 14 118 12 [1,4,10,11,0,7,9,0,0,3,0,6,2] [] Required := by
  refine priced 9997 [(208,p 0x366ad46d729071483111ca40c51862883142),(417,p 0xd9ab51754941c420c3c62902946),(417,p 0x6cd5a8aaa4a0e21061e3148),(416,p 0x6cd5a8aaa420e21061e3148),(625,p 0x548420294a)] ?_
  decide +kernel

theorem step116011 : Forces 14 118 13 [1,4,10,0,11,7,9,0,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116012 : Forces 14 118 13 [1,4,10,12,11,7,9,0,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step151651 : Forces 14 118 14 [1,4,10,0,11,7,9,12,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151652 : Forces 14 118 14 [1,4,10,13,11,7,9,12,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step151653 : Forces 14 118 14 [1,4,10,0,11,7,9,12,13,3,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step151654 : Forces 14 118 14 [1,4,10,0,11,7,9,12,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step116013 : Forces 14 118 13 [1,4,10,0,11,7,9,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151653⟩, True.intro⟩, step151654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116014 : Forces 14 118 13 [1,4,10,0,11,7,9,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116015 : Forces 14 118 13 [1,4,10,0,11,7,9,0,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step69633 : Forces 14 118 12 [1,4,10,0,11,7,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116013⟩, step116014⟩, True.intro⟩, step116015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116016 : Forces 14 118 13 [1,4,10,0,0,7,9,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116017 : Forces 14 118 13 [1,4,10,12,0,7,9,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step151655 : Forces 14 118 14 [1,4,10,0,12,7,9,11,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151656 : Forces 14 118 14 [1,4,10,13,12,7,9,11,0,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step151657 : Forces 14 118 14 [1,4,10,0,12,7,9,11,13,3,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step151658 : Forces 14 118 14 [1,4,10,0,12,7,9,11,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step116018 : Forces 14 118 13 [1,4,10,0,12,7,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151657⟩, True.intro⟩, step151658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116019 : Forces 14 118 13 [1,4,10,0,0,7,9,11,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116020 : Forces 14 118 13 [1,4,10,0,0,7,9,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step69634 : Forces 14 118 12 [1,4,10,0,0,7,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116017⟩, step116018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116019⟩, True.intro⟩, step116020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69635 : Forces 14 118 12 [1,4,10,0,0,7,9,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69636 : Forces 14 118 12 [1,4,10,0,0,7,9,0,0,3,11,6,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36710 : Forces 14 118 11 [1,4,10,0,0,7,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69632⟩, step69633⟩, True.intro⟩, True.intro⟩, step69634⟩, step69635⟩, True.intro⟩, step69636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36711 : Forces 14 118 11 [1,4,0,10,0,7,9,0,0,3,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e290622394834518828c2),(1,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step69637 : Forces 14 118 12 [1,4,0,0,10,7,9,0,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step69638 : Forces 14 118 12 [1,4,11,0,10,7,9,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step69639 : Forces 14 118 12 [1,4,0,11,10,7,9,0,0,3,0,6,2] [] Required := by
  refine priced 34 [(1,p 0x366ad46d72907148308414420834618830c2),(1,p 0x366ad46d72907148308414420834518828c2),(2,p 0xd9ab51754841c420c24418820c2)] ?_
  decide +kernel

theorem step116021 : Forces 14 118 13 [1,4,0,0,10,7,9,11,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116022 : Forces 14 118 13 [1,4,12,0,10,7,9,11,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step151659 : Forces 14 118 14 [1,4,0,12,10,7,9,11,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step151660 : Forces 14 118 14 [1,4,13,12,10,7,9,11,0,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step151661 : Forces 14 118 14 [1,4,0,12,10,7,9,11,13,3,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step151662 : Forces 14 118 14 [1,4,0,12,10,7,9,11,0,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step116023 : Forces 14 118 13 [1,4,0,12,10,7,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151661⟩, True.intro⟩, step151662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116024 : Forces 14 118 13 [1,4,0,0,10,7,9,11,12,3,0,6,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step116025 : Forces 14 118 13 [1,4,0,0,10,7,9,11,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step69640 : Forces 14 118 12 [1,4,0,0,10,7,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116022⟩, step116023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116024⟩, True.intro⟩, step116025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69641 : Forces 14 118 12 [1,4,0,0,10,7,9,0,11,3,0,6,2] [] Required := by
  refine priced 9999 [(602,p 0x366ad435692e520e290610828f34518828c2),(241,p 0x366ad435692e520e250610828f34518828c2),(121,p 0x1b356a16b495210710830b24318818c2),(361,p 0x172d6a1084091c318818c2)] ?_
  decide +kernel

theorem step69642 : Forces 14 118 12 [1,4,0,0,10,7,9,0,0,3,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step36712 : Forces 14 118 11 [1,4,0,0,10,7,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69638⟩, step69639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69640⟩, step69641⟩, True.intro⟩, step69642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69643 : Forces 14 118 12 [1,4,0,0,0,7,9,10,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step69644 : Forces 14 118 12 [1,4,11,0,0,7,9,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step116026 : Forces 14 118 13 [1,4,0,11,0,7,9,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116027 : Forces 14 118 13 [1,4,12,11,0,7,9,10,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step116028 : Forces 14 118 13 [1,4,0,11,12,7,9,10,0,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116029 : Forces 14 118 13 [1,4,0,11,0,7,9,10,12,3,0,6,2] [] Required := by
  refine priced 100 [(1,p 0x6cd5a86ad2316822394834618830c2),(4,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad435692231482c418820c2),(1,p 0x366ad42d692231482c418820c2),(3,p 0x1b356a1e294824418820c2),(1,p 0x1b356a1e294824318818c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step116030 : Forces 14 118 13 [1,4,0,11,0,7,9,10,0,3,12,6,2] [] Required := by
  refine priced 10003 [(556,p 0x325a5025271e314824418820c2),(1111,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step69645 : Forces 14 118 12 [1,4,0,11,0,7,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116027⟩, True.intro⟩, step116028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116029⟩, True.intro⟩, step116030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116031 : Forces 14 118 13 [1,4,0,0,11,7,9,10,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116032 : Forces 14 118 13 [1,4,12,0,11,7,9,10,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step151663 : Forces 14 118 14 [1,4,0,12,11,7,9,10,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step151664 : Forces 14 118 14 [1,4,13,12,11,7,9,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step151665 : Forces 14 118 14 [1,4,0,12,11,7,9,10,13,3,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step151666 : Forces 14 118 14 [1,4,0,12,11,7,9,10,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step116033 : Forces 14 118 13 [1,4,0,12,11,7,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151665⟩, True.intro⟩, step151666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116034 : Forces 14 118 13 [1,4,0,0,11,7,9,10,12,3,0,6,2] [] Required := by
  refine priced 9999 [(233,p 0x6cd5a86ad2356816b38f34518828c2),(465,p 0x366ad4356916b40f34518828c2),(232,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step116035 : Forces 14 118 13 [1,4,0,0,11,7,9,10,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step69646 : Forces 14 118 12 [1,4,0,0,11,7,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116032⟩, step116033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116034⟩, True.intro⟩, step116035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69647 : Forces 14 118 12 [1,4,0,0,0,7,9,10,11,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step69648 : Forces 14 118 12 [1,4,0,0,0,7,9,10,0,3,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step36713 : Forces 14 118 11 [1,4,0,0,0,7,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69644⟩, step69645⟩, step69646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69647⟩, True.intro⟩, step69648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36714 : Forces 14 118 11 [1,4,0,0,0,7,9,0,10,3,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x6cd5a86ad25ca41c520c44f34518828c2),(1,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(1,p 0x6cd5a86ad254a41c420c3cd24418820c2),(1,p 0x5cb5a842103491c318818c2)] ?_
  decide +kernel

theorem step36715 : Forces 14 118 11 [1,4,0,0,0,7,9,0,0,3,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step19429 : Forces 14 118 10 [1,4,0,0,0,7,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36710⟩, step36711⟩, step36712⟩, True.intro⟩, True.intro⟩, step36713⟩, step36714⟩, True.intro⟩, step36715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36716 : Forces 14 118 11 [1,4,0,0,0,7,0,9,0,3,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step69649 : Forces 14 118 12 [1,4,10,0,0,7,0,9,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69650 : Forces 14 118 12 [1,4,10,11,0,7,0,9,0,3,0,6,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step116036 : Forces 14 118 13 [1,4,10,0,11,7,0,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116037 : Forces 14 118 13 [1,4,10,12,11,7,0,9,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step151667 : Forces 14 118 14 [1,4,10,0,11,7,12,9,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151668 : Forces 14 118 14 [1,4,10,13,11,7,12,9,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step185771 : Forces 14 118 18 [1,4,10,0,11,7,12,9,13,3,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185772 : Forces 14 118 18 [1,4,10,17,11,7,12,9,13,3,0,6,2] [] Required := by
  refine collision 3 5 5 8 28 ?_
  decide +kernel

theorem step185773 : Forces 14 118 18 [1,4,10,0,11,7,12,9,13,3,17,6,2] [] Required := by
  refine collision 7 10 10 13 25 ?_
  decide +kernel

theorem step183574 : Forces 14 118 17 [1,4,10,0,11,7,12,9,13,3,0,6,2] [] Required := by
  refine splitGap ?_ step185771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178003 : Forces 14 118 16 [1,4,10,0,11,7,12,9,13,3,0,6,2] [] Required := by
  refine advance 8 10 ?_ step183574
  decide +kernel

theorem step169040 : Forces 14 118 15 [1,4,10,0,11,7,12,9,13,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step178003
  decide +kernel

theorem step151669 : Forces 14 118 14 [1,4,10,0,11,7,12,9,13,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step169040
  decide +kernel

theorem step151670 : Forces 14 118 14 [1,4,10,0,11,7,12,9,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step116038 : Forces 14 118 13 [1,4,10,0,11,7,12,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151669⟩, True.intro⟩, step151670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116039 : Forces 14 118 13 [1,4,10,0,11,7,0,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116040 : Forces 14 118 13 [1,4,10,0,11,7,0,9,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step69651 : Forces 14 118 12 [1,4,10,0,11,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116037⟩, True.intro⟩, True.intro⟩, step116038⟩, True.intro⟩, step116039⟩, True.intro⟩, step116040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116041 : Forces 14 118 13 [1,4,10,0,0,7,11,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116042 : Forces 14 118 13 [1,4,10,12,0,7,11,9,0,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step151671 : Forces 14 118 14 [1,4,10,0,12,7,11,9,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151672 : Forces 14 118 14 [1,4,10,13,12,7,11,9,0,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step185774 : Forces 14 118 18 [1,4,10,0,12,7,11,9,13,3,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185775 : Forces 14 118 18 [1,4,10,17,12,7,11,9,13,3,0,6,2] [] Required := by
  refine collision 3 6 6 10 36 ?_
  decide +kernel

theorem step185776 : Forces 14 118 18 [1,4,10,0,12,7,11,9,13,3,17,6,2] [] Required := by
  refine collision 7 10 10 13 25 ?_
  decide +kernel

theorem step183575 : Forces 14 118 17 [1,4,10,0,12,7,11,9,13,3,0,6,2] [] Required := by
  refine splitGap ?_ step185774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178004 : Forces 14 118 16 [1,4,10,0,12,7,11,9,13,3,0,6,2] [] Required := by
  refine advance 8 10 ?_ step183575
  decide +kernel

theorem step169041 : Forces 14 118 15 [1,4,10,0,12,7,11,9,13,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step178004
  decide +kernel

theorem step151673 : Forces 14 118 14 [1,4,10,0,12,7,11,9,13,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step169041
  decide +kernel

theorem step151674 : Forces 14 118 14 [1,4,10,0,12,7,11,9,0,3,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step116043 : Forces 14 118 13 [1,4,10,0,12,7,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151673⟩, True.intro⟩, step151674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116044 : Forces 14 118 13 [1,4,10,0,0,7,11,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step116045 : Forces 14 118 13 [1,4,10,0,0,7,11,9,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step69652 : Forces 14 118 12 [1,4,10,0,0,7,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116042⟩, step116043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116044⟩, True.intro⟩, step116045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69653 : Forces 14 118 12 [1,4,10,0,0,7,0,9,11,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69654 : Forces 14 118 12 [1,4,10,0,0,7,0,9,0,3,11,6,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36717 : Forces 14 118 11 [1,4,10,0,0,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69650⟩, step69651⟩, True.intro⟩, step69652⟩, True.intro⟩, step69653⟩, True.intro⟩, step69654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36718 : Forces 14 118 11 [1,4,0,10,0,7,0,9,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step69655 : Forces 14 118 12 [1,4,0,0,10,7,0,9,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step116046 : Forces 14 118 13 [1,4,11,0,10,7,0,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116047 : Forces 14 118 13 [1,4,11,12,10,7,0,9,0,3,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step151675 : Forces 14 118 14 [1,4,11,0,10,7,12,9,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151676 : Forces 14 118 14 [1,4,11,13,10,7,12,9,0,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step151677 : Forces 14 118 14 [1,4,11,0,10,7,12,9,13,3,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step151678 : Forces 14 118 14 [1,4,11,0,10,7,12,9,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step116048 : Forces 14 118 13 [1,4,11,0,10,7,12,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151677⟩, True.intro⟩, step151678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116049 : Forces 14 118 13 [1,4,11,0,10,7,0,9,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step116050 : Forces 14 118 13 [1,4,11,0,10,7,0,9,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69656 : Forces 14 118 12 [1,4,11,0,10,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116047⟩, True.intro⟩, True.intro⟩, step116048⟩, True.intro⟩, step116049⟩, True.intro⟩, step116050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69657 : Forces 14 118 12 [1,4,0,11,10,7,0,9,0,3,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cc4a0a94730839441c834618830c2),(555,p 0x1b356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step116051 : Forces 14 118 13 [1,4,0,0,10,7,11,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116052 : Forces 14 118 13 [1,4,12,0,10,7,11,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step116053 : Forces 14 118 13 [1,4,0,12,10,7,11,9,0,3,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a8d9a940a49c524c34618830c2),(555,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step116054 : Forces 14 118 13 [1,4,0,0,10,7,11,9,12,3,0,6,2] [] Required := by
  refine priced 9999 [(233,p 0x6cd5a86ad2356816b38f34518828c2),(465,p 0x366ad4356916b40f34518828c2),(232,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step116055 : Forces 14 118 13 [1,4,0,0,10,7,11,9,0,3,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step69658 : Forces 14 118 12 [1,4,0,0,10,7,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116052⟩, step116053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116054⟩, True.intro⟩, step116055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69659 : Forces 14 118 12 [1,4,0,0,10,7,0,9,11,3,0,6,2] [] Required := by
  refine priced 10003 [(337,p 0x366ad435691ab41728e614728f34618830c2),(450,p 0x366ad4356916b41524e610728f34518828c2),(112,p 0x366ad4356916b41520e60e728d24418820c2)] ?_
  decide +kernel

theorem step69660 : Forces 14 118 12 [1,4,0,0,10,7,0,9,0,3,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step36719 : Forces 14 118 11 [1,4,0,0,10,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69656⟩, step69657⟩, True.intro⟩, True.intro⟩, step69658⟩, True.intro⟩, step69659⟩, True.intro⟩, step69660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69661 : Forces 14 118 12 [1,4,0,0,0,7,10,9,0,3,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step116056 : Forces 14 118 13 [1,4,11,0,0,7,10,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116057 : Forces 14 118 13 [1,4,11,12,0,7,10,9,0,3,0,6,2] [] Required := by
  refine priced 10006 [(152,p 0x1b356a365a50292714931120a40c51862883142),(303,p 0x1b356a365a5029271493111ca40c51852882942),(909,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step116058 : Forces 14 118 13 [1,4,11,0,12,7,10,9,0,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116059 : Forces 14 118 13 [1,4,11,0,0,7,10,9,12,3,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step116060 : Forces 14 118 13 [1,4,11,0,0,7,10,9,0,3,12,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69662 : Forces 14 118 12 [1,4,11,0,0,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116057⟩, step116058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116059⟩, True.intro⟩, step116060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116061 : Forces 14 118 13 [1,4,0,11,0,7,10,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step116062 : Forces 14 118 13 [1,4,12,11,0,7,10,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step116063 : Forces 14 118 13 [1,4,0,11,12,7,10,9,0,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116064 : Forces 14 118 13 [1,4,0,11,0,7,10,9,12,3,0,6,2] [] Required := by
  refine priced 100 [(1,p 0x6cd5a86ad2316822394834618830c2),(4,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad435692231482c418820c2),(1,p 0x366ad42d692231482c418820c2),(3,p 0x1b356a1e294824418820c2),(1,p 0x1b356a1e294824318818c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step116065 : Forces 14 118 13 [1,4,0,11,0,7,10,9,0,3,12,6,2] [] Required := by
  refine priced 10003 [(556,p 0x325a5025271e314824418820c2),(1111,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step69663 : Forces 14 118 12 [1,4,0,11,0,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116062⟩, True.intro⟩, step116063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116064⟩, True.intro⟩, step116065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116066 : Forces 14 118 13 [1,4,0,0,11,7,10,9,0,3,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116067 : Forces 14 118 13 [1,4,12,0,11,7,10,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step151679 : Forces 14 118 14 [1,4,0,12,11,7,10,9,0,3,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step151680 : Forces 14 118 14 [1,4,13,12,11,7,10,9,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step151681 : Forces 14 118 14 [1,4,0,12,11,7,10,9,13,3,0,6,2] [] Required := by
  refine priced 125 [(10,p 0xd9ab50d5a45ad034518828c2),(1,p 0xd9ab50d5a45ad02c418820c2),(3,p 0x6cb5a85ad224418820c2)] ?_
  decide +kernel

theorem step151682 : Forces 14 118 14 [1,4,0,12,11,7,10,9,0,3,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step116068 : Forces 14 118 13 [1,4,0,12,11,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step151679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151681⟩, True.intro⟩, step151682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116069 : Forces 14 118 13 [1,4,0,0,11,7,10,9,12,3,0,6,2] [] Required := by
  refine priced 9999 [(233,p 0x6cd5a86ad2356816b38f34518828c2),(465,p 0x366ad4356916b40f34518828c2),(232,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step116070 : Forces 14 118 13 [1,4,0,0,11,7,10,9,0,3,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step69664 : Forces 14 118 12 [1,4,0,0,11,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step116066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116067⟩, step116068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116069⟩, True.intro⟩, step116070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69665 : Forces 14 118 12 [1,4,0,0,0,7,10,9,11,3,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step69666 : Forces 14 118 12 [1,4,0,0,0,7,10,9,0,3,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step36720 : Forces 14 118 11 [1,4,0,0,0,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step69661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69662⟩, step69663⟩, step69664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69665⟩, True.intro⟩, step69666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36721 : Forces 14 118 11 [1,4,0,0,0,7,0,9,10,3,0,6,2] [] Required := by
  refine priced 10001 [(88,p 0x6cd5a86ad235682a51cc4cf34618830c2),(87,p 0x6cd5a86ad231682a51cc4cf34618830c2),(88,p 0x6cd5a86ad231682a51cc4cf34518828c2),(483,p 0x6cd5a86ad22d682a51cc44f34518828c2),(87,p 0x6cd5a86ad22d682a51cc44d2c518828c2),(132,p 0x6cd5a86ad22d682641cc34b24418820c2)] ?_
  decide +kernel

theorem step36722 : Forces 14 118 11 [1,4,0,0,0,7,0,9,0,3,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step19430 : Forces 14 118 10 [1,4,0,0,0,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step36716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36717⟩, step36718⟩, step36719⟩, True.intro⟩, step36720⟩, True.intro⟩, step36721⟩, True.intro⟩, step36722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19431 : Forces 14 118 10 [1,4,0,0,0,7,0,0,9,3,0,6,2] [] Required := by
  refine priced 49 [(2,p 0xd9ab50d5a4baa51cc44f34518828c2),(2,p 0xd9ab50d5a4baa49cc44f34518828c2),(1,p 0xd9ab50d5a4aa641cc3cb24418820c2),(1,p 0x44739c294a1c318818c2)] ?_
  decide +kernel

theorem step19432 : Forces 14 118 10 [1,4,0,0,0,7,0,0,0,3,9,6,2] [] Required := by
  refine priced 10002 [(833,p 0x36aa641cc3cd24418820c2),(834,p 0x2aaa241cc3cd24418820c2)] ?_
  decide +kernel

end Pure14L118
