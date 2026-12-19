import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32078 : Forces 14 118 11 [1,3,0,0,0,6,8,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step32079 : Forces 14 118 11 [1,3,10,0,0,6,8,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step59682 : Forces 14 118 12 [1,3,0,10,0,6,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59683 : Forces 14 118 12 [1,3,11,10,0,6,8,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102609 : Forces 14 118 13 [1,3,0,10,11,6,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102610 : Forces 14 118 13 [1,3,12,10,11,6,8,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step142901 : Forces 14 118 14 [1,3,0,10,11,6,8,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142902 : Forces 14 118 14 [1,3,13,10,11,6,8,12,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step142903 : Forces 14 118 14 [1,3,0,10,11,6,8,12,13,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step142904 : Forces 14 118 14 [1,3,0,10,11,6,8,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102611 : Forces 14 118 13 [1,3,0,10,11,6,8,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142903⟩, True.intro⟩, step142904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102612 : Forces 14 118 13 [1,3,0,10,11,6,8,0,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step102613 : Forces 14 118 13 [1,3,0,10,11,6,8,0,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59684 : Forces 14 118 12 [1,3,0,10,11,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102611⟩, step102612⟩, True.intro⟩, step102613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102614 : Forces 14 118 13 [1,3,0,10,0,6,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102615 : Forces 14 118 13 [1,3,12,10,0,6,8,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step142905 : Forces 14 118 14 [1,3,0,10,12,6,8,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142906 : Forces 14 118 14 [1,3,13,10,12,6,8,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step142907 : Forces 14 118 14 [1,3,0,10,12,6,8,11,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step142908 : Forces 14 118 14 [1,3,0,10,12,6,8,11,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step102616 : Forces 14 118 13 [1,3,0,10,12,6,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142907⟩, True.intro⟩, step142908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142909 : Forces 14 118 14 [1,3,0,10,0,6,8,11,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142910 : Forces 14 118 14 [1,3,13,10,0,6,8,11,12,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step142911 : Forces 14 118 14 [1,3,0,10,13,6,8,11,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step142912 : Forces 14 118 14 [1,3,0,10,0,6,8,11,12,9,13,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step102617 : Forces 14 118 13 [1,3,0,10,0,6,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step142909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142910⟩, True.intro⟩, step142911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102618 : Forces 14 118 13 [1,3,0,10,0,6,8,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59685 : Forces 14 118 12 [1,3,0,10,0,6,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102615⟩, True.intro⟩, step102616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102617⟩, True.intro⟩, step102618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102619 : Forces 14 118 13 [1,3,0,10,0,6,8,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step142913 : Forces 14 118 14 [1,3,12,10,0,6,8,0,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step142914 : Forces 14 118 14 [1,3,12,10,13,6,8,0,11,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step185489 : Forces 14 118 18 [1,3,12,10,0,6,8,13,11,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step185490 : Forces 14 118 18 [1,3,12,10,17,6,8,13,11,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step185491 : Forces 14 118 18 [1,3,12,10,0,6,8,13,11,9,17,5,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step182339 : Forces 14 118 17 [1,3,12,10,0,6,8,13,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step185489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176276 : Forces 14 118 16 [1,3,12,10,0,6,8,13,11,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182339
  decide +kernel

theorem step165960 : Forces 14 118 15 [1,3,12,10,0,6,8,13,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step176276
  decide +kernel

theorem step142915 : Forces 14 118 14 [1,3,12,10,0,6,8,13,11,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step165960
  decide +kernel

theorem step142916 : Forces 14 118 14 [1,3,12,10,0,6,8,0,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102620 : Forces 14 118 13 [1,3,12,10,0,6,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step142913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142914⟩, True.intro⟩, True.intro⟩, step142915⟩, True.intro⟩, True.intro⟩, step142916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142917 : Forces 14 118 14 [1,3,0,10,12,6,8,0,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142918 : Forces 14 118 14 [1,3,13,10,12,6,8,0,11,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step176277 : Forces 14 118 16 [1,3,0,10,12,6,8,13,11,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step176278 : Forces 14 118 16 [1,3,15,10,12,6,8,13,11,9,0,5,2] [] Required := by
  refine collision 0 5 6 10 41 ?_
  decide +kernel

theorem step176279 : Forces 14 118 16 [1,3,0,10,12,6,8,13,11,9,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step165961 : Forces 14 118 15 [1,3,0,10,12,6,8,13,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step176277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142919 : Forces 14 118 14 [1,3,0,10,12,6,8,13,11,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step165961
  decide +kernel

theorem step142920 : Forces 14 118 14 [1,3,0,10,12,6,8,0,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102621 : Forces 14 118 13 [1,3,0,10,12,6,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step142917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142919⟩, True.intro⟩, True.intro⟩, step142920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102622 : Forces 14 118 13 [1,3,0,10,0,6,8,12,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step102623 : Forces 14 118 13 [1,3,0,10,0,6,8,0,11,9,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59686 : Forces 14 118 12 [1,3,0,10,0,6,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102620⟩, True.intro⟩, step102621⟩, True.intro⟩, True.intro⟩, step102622⟩, True.intro⟩, True.intro⟩, step102623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59687 : Forces 14 118 12 [1,3,0,10,0,6,8,0,0,9,11,5,2] [] Required := by
  refine priced 10001 [(385,p 0xdaa4a0e21061e394824418820c2),(769,p 0xbaa4a0e21061e314824418820c2),(769,p 0xaa6420e21061e314824318818c2)] ?_
  decide +kernel

theorem step32080 : Forces 14 118 11 [1,3,0,10,0,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59683⟩, True.intro⟩, step59684⟩, True.intro⟩, True.intro⟩, step59685⟩, step59686⟩, True.intro⟩, step59687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59688 : Forces 14 118 12 [1,3,0,0,10,6,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step59689 : Forces 14 118 12 [1,3,11,0,10,6,8,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102624 : Forces 14 118 13 [1,3,0,11,10,6,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102625 : Forces 14 118 13 [1,3,12,11,10,6,8,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step142921 : Forces 14 118 14 [1,3,0,11,10,6,8,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142922 : Forces 14 118 14 [1,3,13,11,10,6,8,12,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step176280 : Forces 14 118 16 [1,3,0,11,10,6,8,12,13,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step176281 : Forces 14 118 16 [1,3,15,11,10,6,8,12,13,9,0,5,2] [] Required := by
  refine collision 2 6 6 10 42 ?_
  decide +kernel

theorem step176282 : Forces 14 118 16 [1,3,0,11,10,6,8,12,13,9,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step165962 : Forces 14 118 15 [1,3,0,11,10,6,8,12,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step176280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142923 : Forces 14 118 14 [1,3,0,11,10,6,8,12,13,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step165962
  decide +kernel

theorem step142924 : Forces 14 118 14 [1,3,0,11,10,6,8,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102626 : Forces 14 118 13 [1,3,0,11,10,6,8,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142923⟩, True.intro⟩, step142924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102627 : Forces 14 118 13 [1,3,0,11,10,6,8,0,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step102628 : Forces 14 118 13 [1,3,0,11,10,6,8,0,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step59690 : Forces 14 118 12 [1,3,0,11,10,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102626⟩, step102627⟩, True.intro⟩, step102628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102629 : Forces 14 118 13 [1,3,0,0,10,6,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102630 : Forces 14 118 13 [1,3,12,0,10,6,8,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step142925 : Forces 14 118 14 [1,3,0,12,10,6,8,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142926 : Forces 14 118 14 [1,3,13,12,10,6,8,11,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step142927 : Forces 14 118 14 [1,3,0,12,10,6,8,11,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step142928 : Forces 14 118 14 [1,3,0,12,10,6,8,11,0,9,13,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step102631 : Forces 14 118 13 [1,3,0,12,10,6,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142927⟩, True.intro⟩, step142928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142929 : Forces 14 118 14 [1,3,0,0,10,6,8,11,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142930 : Forces 14 118 14 [1,3,13,0,10,6,8,11,12,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step142931 : Forces 14 118 14 [1,3,0,13,10,6,8,11,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step142932 : Forces 14 118 14 [1,3,0,0,10,6,8,11,12,9,13,5,2] [] Required := by
  refine priced 13 [(1,p 0xf34518828c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step102632 : Forces 14 118 13 [1,3,0,0,10,6,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step142929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142930⟩, step142931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102633 : Forces 14 118 13 [1,3,0,0,10,6,8,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59691 : Forces 14 118 12 [1,3,0,0,10,6,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102630⟩, step102631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102632⟩, True.intro⟩, step102633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102634 : Forces 14 118 13 [1,3,0,0,10,6,8,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102635 : Forces 14 118 13 [1,3,12,0,10,6,8,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step142933 : Forces 14 118 14 [1,3,0,12,10,6,8,0,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142934 : Forces 14 118 14 [1,3,13,12,10,6,8,0,11,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step142935 : Forces 14 118 14 [1,3,0,12,10,6,8,13,11,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step142936 : Forces 14 118 14 [1,3,0,12,10,6,8,0,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102636 : Forces 14 118 13 [1,3,0,12,10,6,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step142933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142935⟩, True.intro⟩, True.intro⟩, step142936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102637 : Forces 14 118 13 [1,3,0,0,10,6,8,12,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step142937 : Forces 14 118 14 [1,3,0,0,10,6,8,0,11,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step142938 : Forces 14 118 14 [1,3,13,0,10,6,8,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142939 : Forces 14 118 14 [1,3,0,13,10,6,8,0,11,9,12,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step142940 : Forces 14 118 14 [1,3,0,0,10,6,8,13,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step102638 : Forces 14 118 13 [1,3,0,0,10,6,8,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step142937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142938⟩, step142939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59692 : Forces 14 118 12 [1,3,0,0,10,6,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102635⟩, step102636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102637⟩, True.intro⟩, True.intro⟩, step102638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59693 : Forces 14 118 12 [1,3,0,0,10,6,8,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32081 : Forces 14 118 11 [1,3,0,0,10,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59689⟩, step59690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59691⟩, step59692⟩, True.intro⟩, step59693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59694 : Forces 14 118 12 [1,3,0,0,0,6,8,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step59695 : Forces 14 118 12 [1,3,11,0,0,6,8,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102639 : Forces 14 118 13 [1,3,0,11,0,6,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step142941 : Forces 14 118 14 [1,3,12,11,0,6,8,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step142942 : Forces 14 118 14 [1,3,12,11,13,6,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step142943 : Forces 14 118 14 [1,3,12,11,0,6,8,10,13,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step142944 : Forces 14 118 14 [1,3,12,11,0,6,8,10,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102640 : Forces 14 118 13 [1,3,12,11,0,6,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142943⟩, True.intro⟩, step142944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102641 : Forces 14 118 13 [1,3,0,11,12,6,8,10,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step142945 : Forces 14 118 14 [1,3,0,11,0,6,8,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142946 : Forces 14 118 14 [1,3,13,11,0,6,8,10,12,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step142947 : Forces 14 118 14 [1,3,0,11,13,6,8,10,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step142948 : Forces 14 118 14 [1,3,0,11,0,6,8,10,12,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102642 : Forces 14 118 13 [1,3,0,11,0,6,8,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step142945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142946⟩, True.intro⟩, step142947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142949 : Forces 14 118 14 [1,3,0,11,0,6,8,10,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step142950 : Forces 14 118 14 [1,3,13,11,0,6,8,10,0,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142951 : Forces 14 118 14 [1,3,0,11,13,6,8,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step142952 : Forces 14 118 14 [1,3,0,11,0,6,8,10,13,9,12,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step102643 : Forces 14 118 13 [1,3,0,11,0,6,8,10,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step142949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142950⟩, True.intro⟩, step142951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59696 : Forces 14 118 12 [1,3,0,11,0,6,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102640⟩, True.intro⟩, step102641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102642⟩, True.intro⟩, step102643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102644 : Forces 14 118 13 [1,3,0,0,11,6,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102645 : Forces 14 118 13 [1,3,12,0,11,6,8,10,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step142953 : Forces 14 118 14 [1,3,0,12,11,6,8,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142954 : Forces 14 118 14 [1,3,13,12,11,6,8,10,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step142955 : Forces 14 118 14 [1,3,0,12,11,6,8,10,13,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step142956 : Forces 14 118 14 [1,3,0,12,11,6,8,10,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102646 : Forces 14 118 13 [1,3,0,12,11,6,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142955⟩, True.intro⟩, step142956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142957 : Forces 14 118 14 [1,3,0,0,11,6,8,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142958 : Forces 14 118 14 [1,3,13,0,11,6,8,10,12,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step142959 : Forces 14 118 14 [1,3,0,13,11,6,8,10,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step142960 : Forces 14 118 14 [1,3,0,0,11,6,8,10,12,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102647 : Forces 14 118 13 [1,3,0,0,11,6,8,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step142957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142958⟩, step142959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102648 : Forces 14 118 13 [1,3,0,0,11,6,8,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59697 : Forces 14 118 12 [1,3,0,0,11,6,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102645⟩, step102646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102647⟩, True.intro⟩, step102648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102649 : Forces 14 118 13 [1,3,0,0,0,6,8,10,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step142961 : Forces 14 118 14 [1,3,12,0,0,6,8,10,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step142962 : Forces 14 118 14 [1,3,12,13,0,6,8,10,11,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step142963 : Forces 14 118 14 [1,3,12,0,13,6,8,10,11,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step142964 : Forces 14 118 14 [1,3,12,0,0,6,8,10,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102650 : Forces 14 118 13 [1,3,12,0,0,6,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step142961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142962⟩, step142963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142965 : Forces 14 118 14 [1,3,0,12,0,6,8,10,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142966 : Forces 14 118 14 [1,3,13,12,0,6,8,10,11,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step142967 : Forces 14 118 14 [1,3,0,12,13,6,8,10,11,9,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142968 : Forces 14 118 14 [1,3,0,12,0,6,8,10,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102651 : Forces 14 118 13 [1,3,0,12,0,6,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step142965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142966⟩, True.intro⟩, step142967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102652 : Forces 14 118 13 [1,3,0,0,12,6,8,10,11,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step102653 : Forces 14 118 13 [1,3,0,0,0,6,8,10,11,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59698 : Forces 14 118 12 [1,3,0,0,0,6,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102650⟩, step102651⟩, step102652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59699 : Forces 14 118 12 [1,3,0,0,0,6,8,10,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32082 : Forces 14 118 11 [1,3,0,0,0,6,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59695⟩, step59696⟩, step59697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59698⟩, True.intro⟩, step59699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59700 : Forces 14 118 12 [1,3,0,0,0,6,8,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step59701 : Forces 14 118 12 [1,3,11,0,0,6,8,0,10,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102654 : Forces 14 118 13 [1,3,0,11,0,6,8,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step142969 : Forces 14 118 14 [1,3,12,11,0,6,8,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step142970 : Forces 14 118 14 [1,3,12,11,13,6,8,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142971 : Forces 14 118 14 [1,3,12,11,0,6,8,13,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step142972 : Forces 14 118 14 [1,3,12,11,0,6,8,0,10,9,13,5,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step102655 : Forces 14 118 13 [1,3,12,11,0,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142970⟩, True.intro⟩, True.intro⟩, step142971⟩, True.intro⟩, True.intro⟩, step142972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142973 : Forces 14 118 14 [1,3,0,11,12,6,8,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142974 : Forces 14 118 14 [1,3,13,11,12,6,8,0,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step142975 : Forces 14 118 14 [1,3,0,11,12,6,8,13,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step142976 : Forces 14 118 14 [1,3,0,11,12,6,8,0,10,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step102656 : Forces 14 118 13 [1,3,0,11,12,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142975⟩, True.intro⟩, True.intro⟩, step142976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142977 : Forces 14 118 14 [1,3,0,11,0,6,8,12,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step176283 : Forces 14 118 16 [1,3,13,11,0,6,8,12,10,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step176284 : Forces 14 118 16 [1,3,13,11,15,6,8,12,10,9,0,5,2] [] Required := by
  refine collision 2 5 6 10 39 ?_
  decide +kernel

theorem step176285 : Forces 14 118 16 [1,3,13,11,0,6,8,12,10,9,15,5,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step165963 : Forces 14 118 15 [1,3,13,11,0,6,8,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step176283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142978 : Forces 14 118 14 [1,3,13,11,0,6,8,12,10,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step165963
  decide +kernel

theorem step142979 : Forces 14 118 14 [1,3,0,11,13,6,8,12,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142980 : Forces 14 118 14 [1,3,0,11,0,6,8,12,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102657 : Forces 14 118 13 [1,3,0,11,0,6,8,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142978⟩, True.intro⟩, step142979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102658 : Forces 14 118 13 [1,3,0,11,0,6,8,0,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59702 : Forces 14 118 12 [1,3,0,11,0,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step102654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102655⟩, True.intro⟩, step102656⟩, True.intro⟩, True.intro⟩, step102657⟩, True.intro⟩, True.intro⟩, step102658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102659 : Forces 14 118 13 [1,3,0,0,11,6,8,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102660 : Forces 14 118 13 [1,3,12,0,11,6,8,0,10,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step142981 : Forces 14 118 14 [1,3,0,12,11,6,8,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142982 : Forces 14 118 14 [1,3,13,12,11,6,8,0,10,9,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step142983 : Forces 14 118 14 [1,3,0,12,11,6,8,13,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step142984 : Forces 14 118 14 [1,3,0,12,11,6,8,0,10,9,13,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step102661 : Forces 14 118 13 [1,3,0,12,11,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142983⟩, True.intro⟩, True.intro⟩, step142984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142985 : Forces 14 118 14 [1,3,0,0,11,6,8,12,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142986 : Forces 14 118 14 [1,3,13,0,11,6,8,12,10,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step142987 : Forces 14 118 14 [1,3,0,13,11,6,8,12,10,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step142988 : Forces 14 118 14 [1,3,0,0,11,6,8,12,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102662 : Forces 14 118 13 [1,3,0,0,11,6,8,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142986⟩, step142987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102663 : Forces 14 118 13 [1,3,0,0,11,6,8,0,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59703 : Forces 14 118 12 [1,3,0,0,11,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step102659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102660⟩, step102661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102662⟩, True.intro⟩, True.intro⟩, step102663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59704 : Forces 14 118 12 [1,3,0,0,0,6,8,11,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step59705 : Forces 14 118 12 [1,3,0,0,0,6,8,0,10,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step32083 : Forces 14 118 11 [1,3,0,0,0,6,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step59700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59701⟩, step59702⟩, step59703⟩, True.intro⟩, True.intro⟩, step59704⟩, True.intro⟩, True.intro⟩, step59705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32084 : Forces 14 118 11 [1,3,0,0,0,6,8,0,0,9,10,5,2] [] Required := by
  refine priced 10000 [(238,p 0x1b54941c420c3cf24418820c2),(476,p 0x1954941c420c3cd24418820c2),(476,p 0x174c841c420c3cd24418820c2),(953,p 0x154c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step17390 : Forces 14 118 10 [1,3,0,0,0,6,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32079⟩, step32080⟩, step32081⟩, True.intro⟩, True.intro⟩, step32082⟩, step32083⟩, True.intro⟩, step32084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17391 : Forces 14 118 10 [1,3,0,0,0,6,8,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step17392 : Forces 14 118 10 [1,3,0,0,0,6,0,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step32085 : Forces 14 118 11 [1,3,9,0,0,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step32086 : Forces 14 118 11 [1,3,9,10,0,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step32087 : Forces 14 118 11 [1,3,9,0,10,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea92948739c2108)] ?_
  decide +kernel

theorem step32088 : Forces 14 118 11 [1,3,9,0,0,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x36baa525025271e58841842082102),(1,p 0x6d54c94a06922106),(1,p 0x5d525291a2108)] ?_
  decide +kernel

theorem step59706 : Forces 14 118 12 [1,3,9,0,0,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step59707 : Forces 14 118 12 [1,3,9,11,0,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step59708 : Forces 14 118 12 [1,3,9,0,11,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step59709 : Forces 14 118 12 [1,3,9,0,0,6,11,8,10,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae529229481e58841842082102),(833,p 0x1b294a1a2108),(833,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step165964 : Forces 14 118 15 [1,3,9,0,0,6,0,8,10,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176286 : Forces 14 118 16 [1,3,9,14,0,6,0,8,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step176287 : Forces 14 118 16 [1,3,9,14,15,6,0,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step176288 : Forces 14 118 16 [1,3,9,14,0,6,15,8,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176289 : Forces 14 118 16 [1,3,9,14,0,6,0,8,10,11,15,5,2] [] Required := by
  refine collision 1 4 9 11 26 ?_
  decide +kernel

theorem step165965 : Forces 14 118 15 [1,3,9,14,0,6,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step176286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176287⟩, True.intro⟩, step176288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176290 : Forces 14 118 16 [1,3,9,0,14,6,0,8,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176291 : Forces 14 118 16 [1,3,9,15,14,6,0,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step176292 : Forces 14 118 16 [1,3,9,0,14,6,15,8,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176293 : Forces 14 118 16 [1,3,9,0,14,6,0,8,10,11,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step165966 : Forces 14 118 15 [1,3,9,0,14,6,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step176290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176291⟩, True.intro⟩, True.intro⟩, step176292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176294 : Forces 14 118 16 [1,3,9,0,0,6,14,8,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step176295 : Forces 14 118 16 [1,3,9,15,0,6,14,8,10,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step176296 : Forces 14 118 16 [1,3,9,0,15,6,14,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step176297 : Forces 14 118 16 [1,3,9,0,0,6,14,8,10,11,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step165967 : Forces 14 118 15 [1,3,9,0,0,6,14,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step176294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176295⟩, step176296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165968 : Forces 14 118 15 [1,3,9,0,0,6,0,8,10,11,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step142989 : Forces 14 118 14 [1,3,9,0,0,6,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step165964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165965⟩, step165966⟩, True.intro⟩, step165967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102664 : Forces 14 118 13 [1,3,9,0,0,6,0,8,10,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step142989
  decide +kernel

theorem step59710 : Forces 14 118 12 [1,3,9,0,0,6,0,8,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step102664
  decide +kernel

theorem step59711 : Forces 14 118 12 [1,3,9,0,0,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32089 : Forces 14 118 11 [1,3,9,0,0,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59707⟩, step59708⟩, True.intro⟩, step59709⟩, True.intro⟩, True.intro⟩, step59710⟩, step59711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59712 : Forces 14 118 12 [1,3,9,0,0,6,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step59713 : Forces 14 118 12 [1,3,9,11,0,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94941120e61a3148),(3333,p 0x12948739c294a)] ?_
  decide +kernel

theorem step59714 : Forces 14 118 12 [1,3,9,0,11,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step59715 : Forces 14 118 12 [1,3,9,0,0,6,11,8,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step165969 : Forces 14 118 15 [1,3,9,0,0,6,0,8,11,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176298 : Forces 14 118 16 [1,3,9,14,0,6,0,8,11,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step176299 : Forces 14 118 16 [1,3,9,14,15,6,0,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step176300 : Forces 14 118 16 [1,3,9,14,0,6,15,8,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176301 : Forces 14 118 16 [1,3,9,14,0,6,0,8,11,10,15,5,2] [] Required := by
  refine priced 5 [(1,p 0x1120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step165970 : Forces 14 118 15 [1,3,9,14,0,6,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step176298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176299⟩, True.intro⟩, step176300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176302 : Forces 14 118 16 [1,3,9,0,14,6,0,8,11,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176303 : Forces 14 118 16 [1,3,9,15,14,6,0,8,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step176304 : Forces 14 118 16 [1,3,9,0,14,6,15,8,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176305 : Forces 14 118 16 [1,3,9,0,14,6,0,8,11,10,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step165971 : Forces 14 118 15 [1,3,9,0,14,6,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step176302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176303⟩, True.intro⟩, True.intro⟩, step176304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176306 : Forces 14 118 16 [1,3,9,0,0,6,14,8,11,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step176307 : Forces 14 118 16 [1,3,9,15,0,6,14,8,11,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step176308 : Forces 14 118 16 [1,3,9,0,15,6,14,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step176309 : Forces 14 118 16 [1,3,9,0,0,6,14,8,11,10,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step165972 : Forces 14 118 15 [1,3,9,0,0,6,14,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step176306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176307⟩, step176308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165973 : Forces 14 118 15 [1,3,9,0,0,6,0,8,11,10,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step142990 : Forces 14 118 14 [1,3,9,0,0,6,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step165969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165970⟩, step165971⟩, True.intro⟩, step165972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102665 : Forces 14 118 13 [1,3,9,0,0,6,0,8,11,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step142990
  decide +kernel

theorem step59716 : Forces 14 118 12 [1,3,9,0,0,6,0,8,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step102665
  decide +kernel

theorem step59717 : Forces 14 118 12 [1,3,9,0,0,6,0,8,0,10,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step32090 : Forces 14 118 11 [1,3,9,0,0,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59713⟩, step59714⟩, True.intro⟩, step59715⟩, True.intro⟩, step59716⟩, True.intro⟩, step59717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32091 : Forces 14 118 11 [1,3,9,0,0,6,0,8,0,0,10,5,2] [] Required := by
  refine priced 20 [(2,p 0x36a92941120e61a58841842082102),(1,p 0xbaa4a504473986922106),(1,p 0xaa64a504473986922106),(3,p 0xaa64a501ce71a2108),(1,p 0x2a4a521ce71a2108),(2,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step17393 : Forces 14 118 10 [1,3,9,0,0,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32086⟩, step32087⟩, True.intro⟩, step32088⟩, True.intro⟩, step32089⟩, step32090⟩, step32091⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
