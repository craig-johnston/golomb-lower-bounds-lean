import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20875 : Forces 14 118 10 [1,7,0,0,0,4,6,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step73806 : Forces 14 118 12 [1,7,9,0,0,4,6,0,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step73807 : Forces 14 118 12 [1,7,9,11,0,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6aa64a0e21061e3148),(1,p 0xdaeaa64a0e21061e3148),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step73808 : Forces 14 118 12 [1,7,9,0,11,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0x6db6d5290714830941488e41872083902),(1389,p 0xdaaaa6420e2106162106),(1111,p 0x6d54c84202108)] ?_
  decide +kernel

theorem step73809 : Forces 14 118 12 [1,7,9,0,0,4,6,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step121207 : Forces 14 118 13 [1,7,9,0,0,4,6,0,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step121208 : Forces 14 118 13 [1,7,9,12,0,4,6,0,11,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x6d92949264a0e21061e3148)] ?_
  decide +kernel

theorem step121209 : Forces 14 118 13 [1,7,9,0,12,4,6,0,11,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121210 : Forces 14 118 13 [1,7,9,0,0,4,6,12,11,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5247922106)] ?_
  decide +kernel

theorem step154713 : Forces 14 118 14 [1,7,9,0,0,4,6,0,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170674 : Forces 14 118 15 [1,7,9,13,0,4,6,0,11,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170675 : Forces 14 118 15 [1,7,9,13,14,4,6,0,11,12,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a),(834,p 0x356b26420e)] ?_
  decide +kernel

theorem step179259 : Forces 14 118 16 [1,7,9,13,0,4,6,14,11,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step179260 : Forces 14 118 16 [1,7,9,13,15,4,6,14,11,12,0,3,2] [] Required := by
  refine collision 2 5 7 10 37 ?_
  decide +kernel

theorem step179261 : Forces 14 118 16 [1,7,9,13,0,4,6,14,11,12,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170676 : Forces 14 118 15 [1,7,9,13,0,4,6,14,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step179259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170677 : Forces 14 118 15 [1,7,9,13,0,4,6,0,11,12,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154714 : Forces 14 118 14 [1,7,9,13,0,4,6,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step170674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170675⟩, True.intro⟩, True.intro⟩, step170676⟩, True.intro⟩, True.intro⟩, step170677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154715 : Forces 14 118 14 [1,7,9,0,13,4,6,0,11,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step154716 : Forces 14 118 14 [1,7,9,0,0,4,6,13,11,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step154717 : Forces 14 118 14 [1,7,9,0,0,4,6,0,11,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step121211 : Forces 14 118 13 [1,7,9,0,0,4,6,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step154713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154714⟩, step154715⟩, True.intro⟩, True.intro⟩, step154716⟩, True.intro⟩, True.intro⟩, step154717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121212 : Forces 14 118 13 [1,7,9,0,0,4,6,0,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73810 : Forces 14 118 12 [1,7,9,0,0,4,6,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step121207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121208⟩, step121209⟩, True.intro⟩, True.intro⟩, step121210⟩, True.intro⟩, step121211⟩, step121212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121213 : Forces 14 118 13 [1,7,9,0,0,4,6,0,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step121214 : Forces 14 118 13 [1,7,9,12,0,4,6,0,0,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ab51554941c4a0c3c72902946),(834,p 0x6cd5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step121215 : Forces 14 118 13 [1,7,9,0,12,4,6,0,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121216 : Forces 14 118 13 [1,7,9,0,0,4,6,12,0,11,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad454a4a04a4e25262268a41842082102),(666,p 0x1b356a2a525025271e68841842082102),(667,p 0x6ad65494a07922106)] ?_
  decide +kernel

theorem step154718 : Forces 14 118 14 [1,7,9,0,0,4,6,0,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170678 : Forces 14 118 15 [1,7,9,13,0,4,6,0,12,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170679 : Forces 14 118 15 [1,7,9,13,14,4,6,0,12,11,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a),(834,p 0x356b26420e)] ?_
  decide +kernel

theorem step179262 : Forces 14 118 16 [1,7,9,13,0,4,6,14,12,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step179263 : Forces 14 118 16 [1,7,9,13,15,4,6,14,12,11,0,3,2] [] Required := by
  refine collision 2 5 7 10 37 ?_
  decide +kernel

theorem step179264 : Forces 14 118 16 [1,7,9,13,0,4,6,14,12,11,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170680 : Forces 14 118 15 [1,7,9,13,0,4,6,14,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step179262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170681 : Forces 14 118 15 [1,7,9,13,0,4,6,0,12,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154719 : Forces 14 118 14 [1,7,9,13,0,4,6,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step170678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170679⟩, True.intro⟩, True.intro⟩, step170680⟩, True.intro⟩, True.intro⟩, step170681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154720 : Forces 14 118 14 [1,7,9,0,13,4,6,0,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step154721 : Forces 14 118 14 [1,7,9,0,0,4,6,13,12,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step154722 : Forces 14 118 14 [1,7,9,0,0,4,6,0,12,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step121217 : Forces 14 118 13 [1,7,9,0,0,4,6,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step154718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154719⟩, step154720⟩, True.intro⟩, True.intro⟩, step154721⟩, True.intro⟩, True.intro⟩, step154722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121218 : Forces 14 118 13 [1,7,9,0,0,4,6,0,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73811 : Forces 14 118 12 [1,7,9,0,0,4,6,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121214⟩, step121215⟩, True.intro⟩, True.intro⟩, step121216⟩, step121217⟩, True.intro⟩, step121218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73812 : Forces 14 118 12 [1,7,9,0,0,4,6,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38787 : Forces 14 118 11 [1,7,9,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73807⟩, step73808⟩, True.intro⟩, True.intro⟩, step73809⟩, step73810⟩, step73811⟩, step73812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20876 : Forces 14 118 10 [1,7,9,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step38787
  decide +kernel

theorem step20877 : Forces 14 118 10 [1,7,0,9,0,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step20878 : Forces 14 118 10 [1,7,0,0,9,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(424,p 0xdb6dae520e29061282913c618830c2),(84,p 0xdb6daa520e250610828f2c418820c2),(85,p 0x6db553210710830d24318818c2),(170,p 0x6d9553210710830d24318818c2),(84,p 0x6d9553210710830d1c318818c2),(509,p 0x6d7553210710830d1c318818c2),(85,p 0x6d7553210710830b1c318818c2),(847,p 0x175494a418c6)] ?_
  decide +kernel

theorem step20879 : Forces 14 118 10 [1,7,0,0,0,4,6,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0xdb6d94940a49c524c44f24418820c2),(952,p 0xdb6a94940949c4a4c44f24418820c2),(239,p 0x6db54a4a04a4e3cd24418820c2),(238,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step73813 : Forces 14 118 12 [1,7,0,0,0,4,6,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step121219 : Forces 14 118 13 [1,7,11,0,0,4,6,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step154723 : Forces 14 118 14 [1,7,11,12,0,4,6,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step154724 : Forces 14 118 14 [1,7,11,12,13,4,6,0,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step154725 : Forces 14 118 14 [1,7,11,12,0,4,6,13,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step170682 : Forces 14 118 15 [1,7,11,12,0,4,6,0,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170683 : Forces 14 118 15 [1,7,11,12,14,4,6,0,9,13,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step170684 : Forces 14 118 15 [1,7,11,12,0,4,6,14,9,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step170685 : Forces 14 118 15 [1,7,11,12,0,4,6,0,9,13,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154726 : Forces 14 118 14 [1,7,11,12,0,4,6,0,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step170682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170683⟩, True.intro⟩, True.intro⟩, step170684⟩, True.intro⟩, True.intro⟩, step170685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154727 : Forces 14 118 14 [1,7,11,12,0,4,6,0,9,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121220 : Forces 14 118 13 [1,7,11,12,0,4,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step154723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154724⟩, True.intro⟩, True.intro⟩, step154725⟩, True.intro⟩, step154726⟩, step154727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121221 : Forces 14 118 13 [1,7,11,0,12,4,6,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(606,p 0x36d9aa495290714830941478e41862083102),(152,p 0x1b54a52499083884182108),(1363,p 0xdaa529244841c2108)] ?_
  decide +kernel

theorem step121222 : Forces 14 118 13 [1,7,11,0,0,4,6,12,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step154728 : Forces 14 118 14 [1,7,11,0,0,4,6,0,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170686 : Forces 14 118 15 [1,7,11,13,0,4,6,0,9,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170687 : Forces 14 118 15 [1,7,11,13,14,4,6,0,9,12,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step170688 : Forces 14 118 15 [1,7,11,13,0,4,6,14,9,12,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step170689 : Forces 14 118 15 [1,7,11,13,0,4,6,0,9,12,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154729 : Forces 14 118 14 [1,7,11,13,0,4,6,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step170686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170687⟩, True.intro⟩, True.intro⟩, step170688⟩, True.intro⟩, True.intro⟩, step170689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170690 : Forces 14 118 15 [1,7,11,0,13,4,6,0,9,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170691 : Forces 14 118 15 [1,7,11,14,13,4,6,0,9,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step170692 : Forces 14 118 15 [1,7,11,0,13,4,6,14,9,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step170693 : Forces 14 118 15 [1,7,11,0,13,4,6,0,9,12,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154730 : Forces 14 118 14 [1,7,11,0,13,4,6,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step170690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170692⟩, True.intro⟩, True.intro⟩, step170693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154731 : Forces 14 118 14 [1,7,11,0,0,4,6,13,9,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step154732 : Forces 14 118 14 [1,7,11,0,0,4,6,0,9,12,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121223 : Forces 14 118 13 [1,7,11,0,0,4,6,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step154728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154729⟩, step154730⟩, True.intro⟩, True.intro⟩, step154731⟩, True.intro⟩, True.intro⟩, step154732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121224 : Forces 14 118 13 [1,7,11,0,0,4,6,0,9,0,12,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1b3149264a0e25061e68841842082102),(556,p 0x14a51321071a2108),(1666,p 0x529421081a2108)] ?_
  decide +kernel

theorem step73814 : Forces 14 118 12 [1,7,11,0,0,4,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121220⟩, step121221⟩, True.intro⟩, True.intro⟩, step121222⟩, True.intro⟩, step121223⟩, step121224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121225 : Forces 14 118 13 [1,7,0,11,0,4,6,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154733 : Forces 14 118 14 [1,7,12,11,0,4,6,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step154734 : Forces 14 118 14 [1,7,12,11,13,4,6,0,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step154735 : Forces 14 118 14 [1,7,12,11,0,4,6,13,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step170694 : Forces 14 118 15 [1,7,12,11,0,4,6,0,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170695 : Forces 14 118 15 [1,7,12,11,14,4,6,0,9,13,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab49729071483094144208)] ?_
  decide +kernel

theorem step170696 : Forces 14 118 15 [1,7,12,11,0,4,6,14,9,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step170697 : Forces 14 118 15 [1,7,12,11,0,4,6,0,9,13,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step154736 : Forces 14 118 14 [1,7,12,11,0,4,6,0,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step170694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170695⟩, True.intro⟩, True.intro⟩, step170696⟩, True.intro⟩, True.intro⟩, step170697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154737 : Forces 14 118 14 [1,7,12,11,0,4,6,0,9,0,13,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b2949264a0e21061e3148)] ?_
  decide +kernel

theorem step121226 : Forces 14 118 13 [1,7,12,11,0,4,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step154733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154734⟩, True.intro⟩, True.intro⟩, step154735⟩, True.intro⟩, step154736⟩, step154737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121227 : Forces 14 118 13 [1,7,0,11,12,4,6,0,9,0,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x36d9aa495290714830941442083c618830c2),(416,p 0x1b6cd524a928389418420a34418820c2),(209,p 0x1b6cc524a928389418420a24418820c2)] ?_
  decide +kernel

theorem step121228 : Forces 14 118 13 [1,7,0,11,0,4,6,12,9,0,0,3,2] [] Required := by
  refine priced 9998 [(66,p 0x36d9aa48a520528e29462641483c618830c2),(662,p 0xdb65a92294822394824418820c2),(729,p 0xdb6529229481e314824418820c2),(132,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step121229 : Forces 14 118 13 [1,7,0,11,0,4,6,0,9,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250622394834418820c2)] ?_
  decide +kernel

theorem step121230 : Forces 14 118 13 [1,7,0,11,0,4,6,0,9,0,12,3,2] [] Required := by
  refine priced 10003 [(270,p 0x1b35492a4a0e25061e39482c418820c2),(271,p 0x1b3549264a0e25061e394824418820c2),(1081,p 0x1b2949264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step73815 : Forces 14 118 12 [1,7,0,11,0,4,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121226⟩, True.intro⟩, step121227⟩, True.intro⟩, True.intro⟩, step121228⟩, True.intro⟩, step121229⟩, step121230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121231 : Forces 14 118 13 [1,7,0,0,11,4,6,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step121232 : Forces 14 118 13 [1,7,12,0,11,4,6,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(606,p 0x36d9aa495290714830941478e41862083102),(152,p 0x1b54a52499083884182108),(1363,p 0xdaa529244841c2108)] ?_
  decide +kernel

theorem step121233 : Forces 14 118 13 [1,7,0,12,11,4,6,0,9,0,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x36d9aa495290714830941442083c618830c2),(416,p 0x1b6cd524a928389418420a34418820c2),(209,p 0x1b6cc524a928389418420a24418820c2)] ?_
  decide +kernel

theorem step121234 : Forces 14 118 13 [1,7,0,0,11,4,6,12,9,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step121235 : Forces 14 118 13 [1,7,0,0,11,4,6,0,9,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step121236 : Forces 14 118 13 [1,7,0,0,11,4,6,0,9,0,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73816 : Forces 14 118 12 [1,7,0,0,11,4,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121232⟩, step121233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121234⟩, True.intro⟩, step121235⟩, step121236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73817 : Forces 14 118 12 [1,7,0,0,0,4,6,11,9,0,0,3,2] [] Required := by
  refine priced 10004 [(152,p 0x6db354916a40a51c528c4d13c618828c2),(303,p 0x36d96a48a520528e44f24418820c2),(757,p 0x1b6ca52452903cd24418820c2),(606,p 0xdaa52923c91c318818c2)] ?_
  decide +kernel

theorem step73818 : Forces 14 118 12 [1,7,0,0,0,4,6,0,9,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step73819 : Forces 14 118 12 [1,7,0,0,0,4,6,0,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50842059218c6)] ?_
  decide +kernel

theorem step38788 : Forces 14 118 11 [1,7,0,0,0,4,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73814⟩, step73815⟩, step73816⟩, True.intro⟩, True.intro⟩, step73817⟩, True.intro⟩, step73818⟩, step73819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20880 : Forces 14 118 10 [1,7,0,0,0,4,6,0,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step38788
  decide +kernel

theorem step73820 : Forces 14 118 12 [1,7,0,0,0,4,6,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step121237 : Forces 14 118 13 [1,7,11,0,0,4,6,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step154738 : Forces 14 118 14 [1,7,11,12,0,4,6,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step154739 : Forces 14 118 14 [1,7,11,12,13,4,6,0,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step154740 : Forces 14 118 14 [1,7,11,12,0,4,6,13,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step170698 : Forces 14 118 15 [1,7,11,12,0,4,6,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170699 : Forces 14 118 15 [1,7,11,12,14,4,6,0,13,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step179265 : Forces 14 118 16 [1,7,11,12,0,4,6,14,13,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step179266 : Forces 14 118 16 [1,7,11,12,15,4,6,14,13,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step179267 : Forces 14 118 16 [1,7,11,12,0,4,6,14,13,9,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170700 : Forces 14 118 15 [1,7,11,12,0,4,6,14,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step179265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170701 : Forces 14 118 15 [1,7,11,12,0,4,6,0,13,9,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154741 : Forces 14 118 14 [1,7,11,12,0,4,6,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170699⟩, True.intro⟩, True.intro⟩, step170700⟩, True.intro⟩, True.intro⟩, step170701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154742 : Forces 14 118 14 [1,7,11,12,0,4,6,0,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121238 : Forces 14 118 13 [1,7,11,12,0,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154739⟩, True.intro⟩, True.intro⟩, step154740⟩, step154741⟩, True.intro⟩, step154742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154743 : Forces 14 118 14 [1,7,11,0,12,4,6,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step154744 : Forces 14 118 14 [1,7,11,13,12,4,6,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step154745 : Forces 14 118 14 [1,7,11,0,12,4,6,13,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step154746 : Forces 14 118 14 [1,7,11,0,12,4,6,0,13,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step154747 : Forces 14 118 14 [1,7,11,0,12,4,6,0,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121239 : Forces 14 118 13 [1,7,11,0,12,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154745⟩, step154746⟩, True.intro⟩, step154747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121240 : Forces 14 118 13 [1,7,11,0,0,4,6,12,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step154748 : Forces 14 118 14 [1,7,11,0,0,4,6,0,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170702 : Forces 14 118 15 [1,7,11,13,0,4,6,0,12,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170703 : Forces 14 118 15 [1,7,11,13,14,4,6,0,12,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step170704 : Forces 14 118 15 [1,7,11,13,0,4,6,14,12,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step170705 : Forces 14 118 15 [1,7,11,13,0,4,6,0,12,9,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154749 : Forces 14 118 14 [1,7,11,13,0,4,6,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step170702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170703⟩, True.intro⟩, True.intro⟩, step170704⟩, True.intro⟩, True.intro⟩, step170705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170706 : Forces 14 118 15 [1,7,11,0,13,4,6,0,12,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170707 : Forces 14 118 15 [1,7,11,14,13,4,6,0,12,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step179268 : Forces 14 118 16 [1,7,11,0,13,4,6,14,12,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179269 : Forces 14 118 16 [1,7,11,15,13,4,6,14,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step179270 : Forces 14 118 16 [1,7,11,0,13,4,6,14,12,9,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170708 : Forces 14 118 15 [1,7,11,0,13,4,6,14,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step179268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170709 : Forces 14 118 15 [1,7,11,0,13,4,6,0,12,9,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step154750 : Forces 14 118 14 [1,7,11,0,13,4,6,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step170706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170708⟩, True.intro⟩, True.intro⟩, step170709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154751 : Forces 14 118 14 [1,7,11,0,0,4,6,13,12,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step154752 : Forces 14 118 14 [1,7,11,0,0,4,6,0,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121241 : Forces 14 118 13 [1,7,11,0,0,4,6,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step154748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154749⟩, step154750⟩, True.intro⟩, True.intro⟩, step154751⟩, True.intro⟩, True.intro⟩, step154752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121242 : Forces 14 118 13 [1,7,11,0,0,4,6,0,0,9,12,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a89083884187922106)] ?_
  decide +kernel

theorem step73821 : Forces 14 118 12 [1,7,11,0,0,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step121237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121238⟩, step121239⟩, True.intro⟩, True.intro⟩, step121240⟩, step121241⟩, True.intro⟩, step121242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121243 : Forces 14 118 13 [1,7,0,11,0,4,6,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154753 : Forces 14 118 14 [1,7,12,11,0,4,6,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step154754 : Forces 14 118 14 [1,7,12,11,13,4,6,0,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step154755 : Forces 14 118 14 [1,7,12,11,0,4,6,13,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step170710 : Forces 14 118 15 [1,7,12,11,0,4,6,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170711 : Forces 14 118 15 [1,7,12,11,14,4,6,0,13,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step170712 : Forces 14 118 15 [1,7,12,11,0,4,6,14,13,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step170713 : Forces 14 118 15 [1,7,12,11,0,4,6,0,13,9,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step154756 : Forces 14 118 14 [1,7,12,11,0,4,6,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170711⟩, True.intro⟩, True.intro⟩, step170712⟩, True.intro⟩, True.intro⟩, step170713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154757 : Forces 14 118 14 [1,7,12,11,0,4,6,0,0,9,13,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xaaa4a0e21061e3148),(667,p 0xaa2420e21061e3148)] ?_
  decide +kernel

theorem step121244 : Forces 14 118 13 [1,7,12,11,0,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154754⟩, True.intro⟩, True.intro⟩, step154755⟩, step154756⟩, True.intro⟩, step154757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121245 : Forces 14 118 13 [1,7,0,11,12,4,6,0,0,9,0,3,2] [] Required := by
  refine priced 10003 [(159,p 0x366ad46d5290714830941442083c618830c2),(635,p 0x1b356a36a928389418420a34418820c2),(476,p 0xd9ab51554941c420c24418820c2)] ?_
  decide +kernel

theorem step121246 : Forces 14 118 13 [1,7,0,11,0,4,6,12,0,9,0,3,2] [] Required := by
  refine priced 4999 [(128,p 0x366ad46ca4a0524e29262239482c418820c2),(385,p 0x366ad454a4a04a4e252622394824418820c2),(256,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step121247 : Forces 14 118 13 [1,7,0,11,0,4,6,0,12,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250622394834418820c2)] ?_
  decide +kernel

theorem step121248 : Forces 14 118 13 [1,7,0,11,0,4,6,0,0,9,12,3,2] [] Required := by
  refine priced 10002 [(476,p 0xdaa520e250622394824418820c2),(476,p 0xbaa4a0e21061e394824418820c2),(238,p 0xba6420e21061e394824418820c2),(477,p 0xaa6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step73822 : Forces 14 118 12 [1,7,0,11,0,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step121243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121244⟩, True.intro⟩, step121245⟩, True.intro⟩, True.intro⟩, step121246⟩, step121247⟩, True.intro⟩, step121248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121249 : Forces 14 118 13 [1,7,0,0,11,4,6,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step154758 : Forces 14 118 14 [1,7,12,0,11,4,6,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step154759 : Forces 14 118 14 [1,7,12,13,11,4,6,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(376,p 0x1b356a36b948389418420a),(422,p 0x1b356a32a948389418420a),(94,p 0xd9ab5174c941c420c),(235,p 0xd98b5154c941c420c),(141,p 0xd96b5154c841c420c),(47,p 0xd5ac9a6420e),(93,p 0x356b264210),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step154760 : Forces 14 118 14 [1,7,12,0,11,4,6,13,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step170714 : Forces 14 118 15 [1,7,12,0,11,4,6,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170715 : Forces 14 118 15 [1,7,12,14,11,4,6,0,13,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step170716 : Forces 14 118 15 [1,7,12,0,11,4,6,14,13,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step170717 : Forces 14 118 15 [1,7,12,0,11,4,6,0,13,9,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step154761 : Forces 14 118 14 [1,7,12,0,11,4,6,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170716⟩, True.intro⟩, True.intro⟩, step170717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154762 : Forces 14 118 14 [1,7,12,0,11,4,6,0,0,9,13,3,2] [] Required := by
  refine priced 3 [(1,p 0xaa2420e2106162106)] ?_
  decide +kernel

theorem step121250 : Forces 14 118 13 [1,7,12,0,11,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154760⟩, step154761⟩, True.intro⟩, step154762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121251 : Forces 14 118 13 [1,7,0,12,11,4,6,0,0,9,0,3,2] [] Required := by
  refine priced 10003 [(159,p 0x366ad46d5290714830941442083c618830c2),(635,p 0x1b356a36a928389418420a34418820c2),(476,p 0xd9ab51554941c420c24418820c2)] ?_
  decide +kernel

theorem step121252 : Forces 14 118 13 [1,7,0,0,11,4,6,12,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1364,p 0x1b356a2a5250252712930f24418820c2),(454,p 0x6cb5a8a9294091c318818c2),(455,p 0x94a418c6)] ?_
  decide +kernel

theorem step121253 : Forces 14 118 13 [1,7,0,0,11,4,6,0,12,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step121254 : Forces 14 118 13 [1,7,0,0,11,4,6,0,0,9,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step73823 : Forces 14 118 12 [1,7,0,0,11,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step121249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121250⟩, step121251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121252⟩, step121253⟩, True.intro⟩, step121254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73824 : Forces 14 118 12 [1,7,0,0,0,4,6,11,0,9,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(526,p 0x6cd5a8b94940a49c4a4c44f24418820c2),(264,p 0x6cd5a8a94940949c4a4c44f24418820c2),(263,p 0x366ad454a4a04a4e3cd24418820c2),(263,p 0x1b316a2a4a503cb24318818c2)] ?_
  decide +kernel

theorem step73825 : Forces 14 118 12 [1,7,0,0,0,4,6,0,11,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step73826 : Forces 14 118 12 [1,7,0,0,0,4,6,0,0,9,11,3,2] [] Required := by
  refine priced 10001 [(423,p 0x1b54941c4a0c44f2c418820c2),(140,p 0x1b54941c420c3cf24418820c2),(282,p 0x1754941c420c3cd24418820c2),(282,p 0x1554941c420c3cd24418820c2),(141,p 0x154c941c420c3cd24418820c2),(281,p 0x154c841c420c3cd24318818c2),(282,p 0xaa2420e3c91c318818c2)] ?_
  decide +kernel

theorem step38789 : Forces 14 118 11 [1,7,0,0,0,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73821⟩, step73822⟩, step73823⟩, True.intro⟩, True.intro⟩, step73824⟩, step73825⟩, True.intro⟩, step73826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20881 : Forces 14 118 10 [1,7,0,0,0,4,6,0,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step38789
  decide +kernel

theorem step20882 : Forces 14 118 10 [1,7,0,0,0,4,6,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(769,p 0x6db4c941c4a0c44f2c418820c2),(385,p 0x6d74c941c420c3cd24418820c2),(384,p 0x2a9a2420e3491c318818c2),(770,p 0x55344841c59218c6),(384,p 0x154c842059218c6)] ?_
  decide +kernel

theorem step11095 : Forces 14 118 9 [1,7,0,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20876⟩, step20877⟩, step20878⟩, True.intro⟩, True.intro⟩, step20879⟩, step20880⟩, step20881⟩, step20882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4729 : Forces 14 118 8 [1,7,0,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11095
  decide +kernel

end Pure14L118
