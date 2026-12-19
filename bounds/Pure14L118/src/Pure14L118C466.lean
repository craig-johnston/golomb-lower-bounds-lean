import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32365 : Forces 14 118 11 [1,3,0,0,0,8,6,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step32366 : Forces 14 118 11 [1,3,10,0,0,8,6,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step60690 : Forces 14 118 12 [1,3,0,10,0,8,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60691 : Forces 14 118 12 [1,3,11,10,0,8,6,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104707 : Forces 14 118 13 [1,3,0,10,11,8,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104708 : Forces 14 118 13 [1,3,12,10,11,8,6,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step144596 : Forces 14 118 14 [1,3,0,10,11,8,6,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144597 : Forces 14 118 14 [1,3,13,10,11,8,6,12,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step144598 : Forces 14 118 14 [1,3,0,10,11,8,6,12,13,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step144599 : Forces 14 118 14 [1,3,0,10,11,8,6,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104709 : Forces 14 118 13 [1,3,0,10,11,8,6,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144598⟩, True.intro⟩, step144599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104710 : Forces 14 118 13 [1,3,0,10,11,8,6,0,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step104711 : Forces 14 118 13 [1,3,0,10,11,8,6,0,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60692 : Forces 14 118 12 [1,3,0,10,11,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104709⟩, step104710⟩, True.intro⟩, step104711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104712 : Forces 14 118 13 [1,3,0,10,0,8,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104713 : Forces 14 118 13 [1,3,12,10,0,8,6,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step144600 : Forces 14 118 14 [1,3,0,10,12,8,6,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144601 : Forces 14 118 14 [1,3,13,10,12,8,6,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144602 : Forces 14 118 14 [1,3,0,10,12,8,6,11,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step144603 : Forces 14 118 14 [1,3,0,10,12,8,6,11,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104714 : Forces 14 118 13 [1,3,0,10,12,8,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144602⟩, True.intro⟩, step144603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144604 : Forces 14 118 14 [1,3,0,10,0,8,6,11,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144605 : Forces 14 118 14 [1,3,13,10,0,8,6,11,12,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step144606 : Forces 14 118 14 [1,3,0,10,13,8,6,11,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step144607 : Forces 14 118 14 [1,3,0,10,0,8,6,11,12,9,13,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step104715 : Forces 14 118 13 [1,3,0,10,0,8,6,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144605⟩, True.intro⟩, step144606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104716 : Forces 14 118 13 [1,3,0,10,0,8,6,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60693 : Forces 14 118 12 [1,3,0,10,0,8,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104713⟩, True.intro⟩, step104714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104715⟩, True.intro⟩, step104716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104717 : Forces 14 118 13 [1,3,0,10,0,8,6,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step144608 : Forces 14 118 14 [1,3,12,10,0,8,6,0,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step144609 : Forces 14 118 14 [1,3,12,10,13,8,6,0,11,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step185543 : Forces 14 118 18 [1,3,12,10,0,8,6,13,11,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step185544 : Forces 14 118 18 [1,3,12,10,17,8,6,13,11,9,0,5,2] [] Required := by
  refine collision 2 5 6 10 39 ?_
  decide +kernel

theorem step185545 : Forces 14 118 18 [1,3,12,10,0,8,6,13,11,9,17,5,2] [] Required := by
  refine collision 7 9 10 13 24 ?_
  decide +kernel

theorem step182497 : Forces 14 118 17 [1,3,12,10,0,8,6,13,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step185543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176568 : Forces 14 118 16 [1,3,12,10,0,8,6,13,11,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182497
  decide +kernel

theorem step166301 : Forces 14 118 15 [1,3,12,10,0,8,6,13,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step176568
  decide +kernel

theorem step144610 : Forces 14 118 14 [1,3,12,10,0,8,6,13,11,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step166301
  decide +kernel

theorem step144611 : Forces 14 118 14 [1,3,12,10,0,8,6,0,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104718 : Forces 14 118 13 [1,3,12,10,0,8,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144609⟩, True.intro⟩, True.intro⟩, step144610⟩, True.intro⟩, True.intro⟩, step144611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104719 : Forces 14 118 13 [1,3,0,10,12,8,6,0,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step144612 : Forces 14 118 14 [1,3,0,10,0,8,6,12,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144613 : Forces 14 118 14 [1,3,13,10,0,8,6,12,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step144614 : Forces 14 118 14 [1,3,0,10,13,8,6,12,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step144615 : Forces 14 118 14 [1,3,0,10,0,8,6,12,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104720 : Forces 14 118 13 [1,3,0,10,0,8,6,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144613⟩, True.intro⟩, step144614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104721 : Forces 14 118 13 [1,3,0,10,0,8,6,0,11,9,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60694 : Forces 14 118 12 [1,3,0,10,0,8,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step104717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104718⟩, True.intro⟩, step104719⟩, True.intro⟩, True.intro⟩, step104720⟩, True.intro⟩, True.intro⟩, step104721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60695 : Forces 14 118 12 [1,3,0,10,0,8,6,0,0,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step32367 : Forces 14 118 11 [1,3,0,10,0,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60691⟩, True.intro⟩, step60692⟩, True.intro⟩, True.intro⟩, step60693⟩, step60694⟩, True.intro⟩, step60695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60696 : Forces 14 118 12 [1,3,0,0,10,8,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step60697 : Forces 14 118 12 [1,3,11,0,10,8,6,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104722 : Forces 14 118 13 [1,3,0,11,10,8,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104723 : Forces 14 118 13 [1,3,12,11,10,8,6,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step104724 : Forces 14 118 13 [1,3,0,11,10,8,6,12,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step104725 : Forces 14 118 13 [1,3,0,11,10,8,6,0,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step104726 : Forces 14 118 13 [1,3,0,11,10,8,6,0,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step60698 : Forces 14 118 12 [1,3,0,11,10,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104724⟩, step104725⟩, True.intro⟩, step104726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104727 : Forces 14 118 13 [1,3,0,0,10,8,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104728 : Forces 14 118 13 [1,3,12,0,10,8,6,11,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step144616 : Forces 14 118 14 [1,3,0,12,10,8,6,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144617 : Forces 14 118 14 [1,3,13,12,10,8,6,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144618 : Forces 14 118 14 [1,3,0,12,10,8,6,11,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step144619 : Forces 14 118 14 [1,3,0,12,10,8,6,11,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step104729 : Forces 14 118 13 [1,3,0,12,10,8,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144618⟩, True.intro⟩, step144619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144620 : Forces 14 118 14 [1,3,0,0,10,8,6,11,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144621 : Forces 14 118 14 [1,3,13,0,10,8,6,11,12,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144622 : Forces 14 118 14 [1,3,0,13,10,8,6,11,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step144623 : Forces 14 118 14 [1,3,0,0,10,8,6,11,12,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step104730 : Forces 14 118 13 [1,3,0,0,10,8,6,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144621⟩, step144622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104731 : Forces 14 118 13 [1,3,0,0,10,8,6,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60699 : Forces 14 118 12 [1,3,0,0,10,8,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104728⟩, step104729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104730⟩, True.intro⟩, step104731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104732 : Forces 14 118 13 [1,3,0,0,10,8,6,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step144624 : Forces 14 118 14 [1,3,12,0,10,8,6,0,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step144625 : Forces 14 118 14 [1,3,12,13,10,8,6,0,11,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step144626 : Forces 14 118 14 [1,3,12,0,10,8,6,13,11,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step144627 : Forces 14 118 14 [1,3,12,0,10,8,6,0,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104733 : Forces 14 118 13 [1,3,12,0,10,8,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144626⟩, True.intro⟩, True.intro⟩, step144627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144628 : Forces 14 118 14 [1,3,0,12,10,8,6,0,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step144629 : Forces 14 118 14 [1,3,13,12,10,8,6,0,11,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step144630 : Forces 14 118 14 [1,3,0,12,10,8,6,13,11,9,0,5,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step144631 : Forces 14 118 14 [1,3,0,12,10,8,6,0,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104734 : Forces 14 118 13 [1,3,0,12,10,8,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144630⟩, True.intro⟩, True.intro⟩, step144631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104735 : Forces 14 118 13 [1,3,0,0,10,8,6,12,11,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step144632 : Forces 14 118 14 [1,3,0,0,10,8,6,0,11,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step144633 : Forces 14 118 14 [1,3,13,0,10,8,6,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144634 : Forces 14 118 14 [1,3,0,13,10,8,6,0,11,9,12,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step144635 : Forces 14 118 14 [1,3,0,0,10,8,6,13,11,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step104736 : Forces 14 118 13 [1,3,0,0,10,8,6,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step144632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144633⟩, step144634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60700 : Forces 14 118 12 [1,3,0,0,10,8,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step104732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104733⟩, step104734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104735⟩, True.intro⟩, True.intro⟩, step104736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60701 : Forces 14 118 12 [1,3,0,0,10,8,6,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32368 : Forces 14 118 11 [1,3,0,0,10,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60697⟩, step60698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60699⟩, step60700⟩, True.intro⟩, step60701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60702 : Forces 14 118 12 [1,3,0,0,0,8,6,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step60703 : Forces 14 118 12 [1,3,11,0,0,8,6,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104737 : Forces 14 118 13 [1,3,0,11,0,8,6,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104738 : Forces 14 118 13 [1,3,12,11,0,8,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144636 : Forces 14 118 14 [1,3,0,11,12,8,6,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144637 : Forces 14 118 14 [1,3,13,11,12,8,6,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144638 : Forces 14 118 14 [1,3,0,11,12,8,6,10,13,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step144639 : Forces 14 118 14 [1,3,0,11,12,8,6,10,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104739 : Forces 14 118 13 [1,3,0,11,12,8,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144638⟩, True.intro⟩, step144639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144640 : Forces 14 118 14 [1,3,0,11,0,8,6,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144641 : Forces 14 118 14 [1,3,13,11,0,8,6,10,12,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step144642 : Forces 14 118 14 [1,3,0,11,13,8,6,10,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step144643 : Forces 14 118 14 [1,3,0,11,0,8,6,10,12,9,13,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step104740 : Forces 14 118 13 [1,3,0,11,0,8,6,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144641⟩, True.intro⟩, step144642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144644 : Forces 14 118 14 [1,3,0,11,0,8,6,10,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step144645 : Forces 14 118 14 [1,3,13,11,0,8,6,10,0,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144646 : Forces 14 118 14 [1,3,0,11,13,8,6,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step144647 : Forces 14 118 14 [1,3,0,11,0,8,6,10,13,9,12,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step104741 : Forces 14 118 13 [1,3,0,11,0,8,6,10,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step144644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144645⟩, True.intro⟩, step144646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60704 : Forces 14 118 12 [1,3,0,11,0,8,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104738⟩, True.intro⟩, step104739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104740⟩, True.intro⟩, step104741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104742 : Forces 14 118 13 [1,3,0,0,11,8,6,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104743 : Forces 14 118 13 [1,3,12,0,11,8,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144648 : Forces 14 118 14 [1,3,0,12,11,8,6,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144649 : Forces 14 118 14 [1,3,13,12,11,8,6,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144650 : Forces 14 118 14 [1,3,0,12,11,8,6,10,13,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step144651 : Forces 14 118 14 [1,3,0,12,11,8,6,10,0,9,13,5,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step104744 : Forces 14 118 13 [1,3,0,12,11,8,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144650⟩, True.intro⟩, step144651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144652 : Forces 14 118 14 [1,3,0,0,11,8,6,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144653 : Forces 14 118 14 [1,3,13,0,11,8,6,10,12,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144654 : Forces 14 118 14 [1,3,0,13,11,8,6,10,12,9,0,5,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step144655 : Forces 14 118 14 [1,3,0,0,11,8,6,10,12,9,13,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step104745 : Forces 14 118 13 [1,3,0,0,11,8,6,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144653⟩, step144654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104746 : Forces 14 118 13 [1,3,0,0,11,8,6,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60705 : Forces 14 118 12 [1,3,0,0,11,8,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104743⟩, step104744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104745⟩, True.intro⟩, step104746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104747 : Forces 14 118 13 [1,3,0,0,0,8,6,10,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step104748 : Forces 14 118 13 [1,3,12,0,0,8,6,10,11,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144656 : Forces 14 118 14 [1,3,0,12,0,8,6,10,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144657 : Forces 14 118 14 [1,3,13,12,0,8,6,10,11,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144658 : Forces 14 118 14 [1,3,0,12,13,8,6,10,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144659 : Forces 14 118 14 [1,3,0,12,0,8,6,10,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104749 : Forces 14 118 13 [1,3,0,12,0,8,6,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144657⟩, True.intro⟩, step144658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104750 : Forces 14 118 13 [1,3,0,0,12,8,6,10,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step104751 : Forces 14 118 13 [1,3,0,0,0,8,6,10,11,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step60706 : Forces 14 118 12 [1,3,0,0,0,8,6,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step104747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104748⟩, step104749⟩, step104750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60707 : Forces 14 118 12 [1,3,0,0,0,8,6,10,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32369 : Forces 14 118 11 [1,3,0,0,0,8,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60703⟩, step60704⟩, step60705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60706⟩, True.intro⟩, step60707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60708 : Forces 14 118 12 [1,3,0,0,0,8,6,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step60709 : Forces 14 118 12 [1,3,11,0,0,8,6,0,10,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step104752 : Forces 14 118 13 [1,3,0,11,0,8,6,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step144660 : Forces 14 118 14 [1,3,12,11,0,8,6,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step144661 : Forces 14 118 14 [1,3,12,11,13,8,6,0,10,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step144662 : Forces 14 118 14 [1,3,12,11,0,8,6,13,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step144663 : Forces 14 118 14 [1,3,12,11,0,8,6,0,10,9,13,5,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step104753 : Forces 14 118 13 [1,3,12,11,0,8,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144661⟩, True.intro⟩, True.intro⟩, step144662⟩, True.intro⟩, True.intro⟩, step144663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144664 : Forces 14 118 14 [1,3,0,11,12,8,6,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step144665 : Forces 14 118 14 [1,3,13,11,12,8,6,0,10,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step144666 : Forces 14 118 14 [1,3,0,11,12,8,6,13,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step144667 : Forces 14 118 14 [1,3,0,11,12,8,6,0,10,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104754 : Forces 14 118 13 [1,3,0,11,12,8,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144666⟩, True.intro⟩, True.intro⟩, step144667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144668 : Forces 14 118 14 [1,3,0,11,0,8,6,12,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144669 : Forces 14 118 14 [1,3,13,11,0,8,6,12,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step144670 : Forces 14 118 14 [1,3,0,11,13,8,6,12,10,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step144671 : Forces 14 118 14 [1,3,0,11,0,8,6,12,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104755 : Forces 14 118 13 [1,3,0,11,0,8,6,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144669⟩, True.intro⟩, step144670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104756 : Forces 14 118 13 [1,3,0,11,0,8,6,0,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60710 : Forces 14 118 12 [1,3,0,11,0,8,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step104752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104753⟩, True.intro⟩, step104754⟩, True.intro⟩, True.intro⟩, step104755⟩, True.intro⟩, True.intro⟩, step104756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60711 : Forces 14 118 12 [1,3,0,0,11,8,6,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step104757 : Forces 14 118 13 [1,3,0,0,0,8,6,11,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step104758 : Forces 14 118 13 [1,3,12,0,0,8,6,11,10,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step144672 : Forces 14 118 14 [1,3,0,12,0,8,6,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144673 : Forces 14 118 14 [1,3,13,12,0,8,6,11,10,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144674 : Forces 14 118 14 [1,3,0,12,13,8,6,11,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144675 : Forces 14 118 14 [1,3,0,12,0,8,6,11,10,9,13,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step104759 : Forces 14 118 13 [1,3,0,12,0,8,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144673⟩, True.intro⟩, step144674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144676 : Forces 14 118 14 [1,3,0,0,12,8,6,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144677 : Forces 14 118 14 [1,3,13,0,12,8,6,11,10,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144678 : Forces 14 118 14 [1,3,0,13,12,8,6,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step144679 : Forces 14 118 14 [1,3,0,0,12,8,6,11,10,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104760 : Forces 14 118 13 [1,3,0,0,12,8,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144677⟩, step144678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104761 : Forces 14 118 13 [1,3,0,0,0,8,6,11,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60712 : Forces 14 118 12 [1,3,0,0,0,8,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step104757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104758⟩, step104759⟩, step104760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60713 : Forces 14 118 12 [1,3,0,0,0,8,6,0,10,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step32370 : Forces 14 118 11 [1,3,0,0,0,8,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step60708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60709⟩, step60710⟩, step60711⟩, True.intro⟩, True.intro⟩, step60712⟩, True.intro⟩, True.intro⟩, step60713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32371 : Forces 14 118 11 [1,3,0,0,0,8,6,0,0,9,10,5,2] [] Required := by
  refine priced 10000 [(238,p 0x1b54941c420c3cf24418820c2),(476,p 0x1954941c420c3cd24418820c2),(476,p 0x174c841c420c3cd24418820c2),(953,p 0x154c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step17446 : Forces 14 118 10 [1,3,0,0,0,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32366⟩, step32367⟩, step32368⟩, True.intro⟩, True.intro⟩, step32369⟩, step32370⟩, True.intro⟩, step32371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17447 : Forces 14 118 10 [1,3,0,0,0,8,6,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step17448 : Forces 14 118 10 [1,3,0,0,0,0,6,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step17449 : Forces 14 118 10 [1,3,9,0,0,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a46962108)] ?_
  decide +kernel

end Pure14L118
