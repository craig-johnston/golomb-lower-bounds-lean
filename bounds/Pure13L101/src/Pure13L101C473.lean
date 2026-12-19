import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28669 : Forces 13 101 9 [1,4,0,7,0,0,0,0,2,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step28670 : Forces 13 101 9 [1,4,8,7,0,0,0,0,2,0,6,3] [] Required := by
  refine priced 10001 [(154,p 0x3262926534cf18a40a51852882942),(769,p 0x3262925534cf18a40a51852882942),(308,p 0x64c5249a689e3148),(154,p 0x64c5249a689a3148),(230,p 0x54a5249a67962948)] ?_
  decide +kernel

theorem step113887 : Forces 13 101 11 [1,4,0,7,8,0,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step113888 : Forces 13 101 11 [1,4,10,7,8,0,0,0,2,0,6,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step181707 : Forces 13 101 12 [1,4,0,7,8,10,0,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181708 : Forces 13 101 12 [1,4,11,7,8,10,0,0,2,0,6,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step269530 : Forces 13 101 13 [1,4,0,7,8,10,11,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269531 : Forces 13 101 13 [1,4,12,7,8,10,11,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step269532 : Forces 13 101 13 [1,4,0,7,8,10,11,12,2,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step269533 : Forces 13 101 13 [1,4,0,7,8,10,11,0,2,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step181709 : Forces 13 101 12 [1,4,0,7,8,10,11,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269532⟩, True.intro⟩, step269533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181710 : Forces 13 101 12 [1,4,0,7,8,10,0,11,2,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step181711 : Forces 13 101 12 [1,4,0,7,8,10,0,0,2,11,6,3] [] Required := by
  refine priced 10000 [(667,p 0x32a92730739439c82c518828c2),(666,p 0x154c739839ca24418820c2)] ?_
  decide +kernel

theorem step113889 : Forces 13 101 11 [1,4,0,7,8,10,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181709⟩, step181710⟩, True.intro⟩, step181711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181712 : Forces 13 101 12 [1,4,0,7,8,0,10,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181713 : Forces 13 101 12 [1,4,11,7,8,0,10,0,2,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step269534 : Forces 13 101 13 [1,4,0,7,8,11,10,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269535 : Forces 13 101 13 [1,4,12,7,8,11,10,0,2,0,6,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step269536 : Forces 13 101 13 [1,4,0,7,8,11,10,12,2,0,6,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269537 : Forces 13 101 13 [1,4,0,7,8,11,10,0,2,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step181714 : Forces 13 101 12 [1,4,0,7,8,11,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269536⟩, True.intro⟩, step269537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181715 : Forces 13 101 12 [1,4,0,7,8,0,10,11,2,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c9314398834518828c2),(527,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step181716 : Forces 13 101 12 [1,4,0,7,8,0,10,0,2,11,6,3] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step113890 : Forces 13 101 11 [1,4,0,7,8,0,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181713⟩, True.intro⟩, True.intro⟩, step181714⟩, True.intro⟩, step181715⟩, True.intro⟩, step181716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113891 : Forces 13 101 11 [1,4,0,7,8,0,0,10,2,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step113892 : Forces 13 101 11 [1,4,0,7,8,0,0,0,2,10,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x5d33c7314318824418820c2),(1666,p 0x1e318c)] ?_
  decide +kernel

theorem step61218 : Forces 13 101 10 [1,4,0,7,8,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113888⟩, True.intro⟩, True.intro⟩, step113889⟩, step113890⟩, step113891⟩, True.intro⟩, step113892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28671 : Forces 13 101 9 [1,4,0,7,8,0,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61218
  decide +kernel

theorem step113893 : Forces 13 101 11 [1,4,0,7,0,8,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113894 : Forces 13 101 11 [1,4,10,7,0,8,0,0,2,0,6,3] [] Required := by
  refine priced 10003 [(1071,p 0x1931492a992730f18a40a51852882942),(358,p 0x32629255324e61a3148)] ?_
  decide +kernel

theorem step181717 : Forces 13 101 12 [1,4,0,7,10,8,0,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181718 : Forces 13 101 12 [1,4,11,7,10,8,0,0,2,0,6,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step269538 : Forces 13 101 13 [1,4,0,7,10,8,11,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269539 : Forces 13 101 13 [1,4,12,7,10,8,11,0,2,0,6,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step269540 : Forces 13 101 13 [1,4,0,7,10,8,11,12,2,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step269541 : Forces 13 101 13 [1,4,0,7,10,8,11,0,2,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step181719 : Forces 13 101 12 [1,4,0,7,10,8,11,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269540⟩, True.intro⟩, step269541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269542 : Forces 13 101 13 [1,4,0,7,10,8,0,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step269543 : Forces 13 101 13 [1,4,12,7,10,8,0,11,2,0,6,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step269544 : Forces 13 101 13 [1,4,0,7,10,8,12,11,2,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step269545 : Forces 13 101 13 [1,4,0,7,10,8,0,11,2,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step181720 : Forces 13 101 12 [1,4,0,7,10,8,0,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269544⟩, True.intro⟩, True.intro⟩, step269545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181721 : Forces 13 101 12 [1,4,0,7,10,8,0,0,2,11,6,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step113895 : Forces 13 101 11 [1,4,0,7,10,8,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181719⟩, step181720⟩, True.intro⟩, step181721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181722 : Forces 13 101 12 [1,4,0,7,0,8,10,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step181723 : Forces 13 101 12 [1,4,11,7,0,8,10,0,2,0,6,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step181724 : Forces 13 101 12 [1,4,0,7,11,8,10,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step269546 : Forces 13 101 13 [1,4,0,7,0,8,10,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269547 : Forces 13 101 13 [1,4,12,7,0,8,10,11,2,0,6,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step408762 : Forces 13 101 15 [1,4,0,7,12,8,10,11,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408763 : Forces 13 101 15 [1,4,14,7,12,8,10,11,2,0,6,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step408764 : Forces 13 101 15 [1,4,0,7,12,8,10,11,2,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step358605 : Forces 13 101 14 [1,4,0,7,12,8,10,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step408762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269548 : Forces 13 101 13 [1,4,0,7,12,8,10,11,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step358605
  decide +kernel

theorem step269549 : Forces 13 101 13 [1,4,0,7,0,8,10,11,2,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step181725 : Forces 13 101 12 [1,4,0,7,0,8,10,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269547⟩, True.intro⟩, step269548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181726 : Forces 13 101 12 [1,4,0,7,0,8,10,0,2,11,6,3] [] Required := by
  refine priced 25 [(1,p 0x32520e25061e39482c418820c2),(3,p 0x1525071e314824418820c2)] ?_
  decide +kernel

theorem step113896 : Forces 13 101 11 [1,4,0,7,0,8,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181723⟩, True.intro⟩, step181724⟩, True.intro⟩, True.intro⟩, step181725⟩, True.intro⟩, step181726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181727 : Forces 13 101 12 [1,4,0,7,0,8,0,10,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181728 : Forces 13 101 12 [1,4,11,7,0,8,0,10,2,0,6,3] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520992730f18a40a51852882942),(1,p 0x39ce)] ?_
  decide +kernel

theorem step358606 : Forces 13 101 14 [1,4,0,7,11,8,0,10,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358607 : Forces 13 101 14 [1,4,13,7,11,8,0,10,2,0,6,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step358608 : Forces 13 101 14 [1,4,0,7,11,8,13,10,2,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step358609 : Forces 13 101 14 [1,4,0,7,11,8,0,10,2,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step269550 : Forces 13 101 13 [1,4,0,7,11,8,0,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step358606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358608⟩, True.intro⟩, True.intro⟩, step358609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181729 : Forces 13 101 12 [1,4,0,7,11,8,0,10,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step269550
  decide +kernel

theorem step358610 : Forces 13 101 14 [1,4,0,7,0,8,11,10,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408765 : Forces 13 101 15 [1,4,13,7,0,8,11,10,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step408766 : Forces 13 101 15 [1,4,13,7,14,8,11,10,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step408767 : Forces 13 101 15 [1,4,13,7,0,8,11,10,2,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step358611 : Forces 13 101 14 [1,4,13,7,0,8,11,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step408765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358612 : Forces 13 101 14 [1,4,0,7,13,8,11,10,2,0,6,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step358613 : Forces 13 101 14 [1,4,0,7,0,8,11,10,2,13,6,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step269551 : Forces 13 101 13 [1,4,0,7,0,8,11,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step358610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358611⟩, True.intro⟩, step358612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181730 : Forces 13 101 12 [1,4,0,7,0,8,11,10,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step269551
  decide +kernel

theorem step181731 : Forces 13 101 12 [1,4,0,7,0,8,0,10,2,11,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113897 : Forces 13 101 11 [1,4,0,7,0,8,0,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step181727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181728⟩, True.intro⟩, step181729⟩, True.intro⟩, step181730⟩, True.intro⟩, True.intro⟩, step181731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113898 : Forces 13 101 11 [1,4,0,7,0,8,0,0,2,10,6,3] [] Required := by
  refine priced 10000 [(238,p 0x65524e61e394824418820c2),(952,p 0x5531ce61e314824418820c2),(715,p 0x5511ce61a314824318818c2),(952,p 0x739c294a)] ?_
  decide +kernel

theorem step61219 : Forces 13 101 10 [1,4,0,7,0,8,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113894⟩, True.intro⟩, step113895⟩, True.intro⟩, step113896⟩, step113897⟩, True.intro⟩, step113898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28672 : Forces 13 101 9 [1,4,0,7,0,8,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61219
  decide +kernel

theorem step113899 : Forces 13 101 11 [1,4,0,7,0,0,8,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step113900 : Forces 13 101 11 [1,4,10,7,0,0,8,0,2,0,6,3] [] Required := by
  refine priced 9998 [(1111,p 0x1931492a4a0e4cf18a40a51852882942),(370,p 0x3262924c941c79a2948),(741,p 0x8420318c)] ?_
  decide +kernel

theorem step181732 : Forces 13 101 12 [1,4,0,7,10,0,8,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181733 : Forces 13 101 12 [1,4,11,7,10,0,8,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269552 : Forces 13 101 13 [1,4,0,7,10,11,8,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269553 : Forces 13 101 13 [1,4,12,7,10,11,8,0,2,0,6,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step269554 : Forces 13 101 13 [1,4,0,7,10,11,8,12,2,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269555 : Forces 13 101 13 [1,4,0,7,10,11,8,0,2,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step181734 : Forces 13 101 12 [1,4,0,7,10,11,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269554⟩, True.intro⟩, step269555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181735 : Forces 13 101 12 [1,4,0,7,10,0,8,11,2,0,6,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c9314398834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step181736 : Forces 13 101 12 [1,4,0,7,10,0,8,0,2,11,6,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step113901 : Forces 13 101 11 [1,4,0,7,10,0,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181733⟩, True.intro⟩, True.intro⟩, step181734⟩, True.intro⟩, step181735⟩, True.intro⟩, step181736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181737 : Forces 13 101 12 [1,4,0,7,0,10,8,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step181738 : Forces 13 101 12 [1,4,11,7,0,10,8,0,2,0,6,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step181739 : Forces 13 101 12 [1,4,0,7,11,10,8,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step269556 : Forces 13 101 13 [1,4,0,7,0,10,8,11,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269557 : Forces 13 101 13 [1,4,12,7,0,10,8,11,2,0,6,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step269558 : Forces 13 101 13 [1,4,0,7,12,10,8,11,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step269559 : Forces 13 101 13 [1,4,0,7,0,10,8,11,2,12,6,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step181740 : Forces 13 101 12 [1,4,0,7,0,10,8,11,2,0,6,3] [] Required := by
  refine splitGap ?_ step269556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269557⟩, True.intro⟩, step269558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181741 : Forces 13 101 12 [1,4,0,7,0,10,8,0,2,11,6,3] [] Required := by
  refine priced 25 [(1,p 0x32520e25061e39482c418820c2),(3,p 0x1525071e314824418820c2)] ?_
  decide +kernel

theorem step113902 : Forces 13 101 11 [1,4,0,7,0,10,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181738⟩, True.intro⟩, step181739⟩, True.intro⟩, True.intro⟩, step181740⟩, True.intro⟩, step181741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181742 : Forces 13 101 12 [1,4,0,7,0,0,8,10,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step181743 : Forces 13 101 12 [1,4,11,7,0,0,8,10,2,0,6,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step181744 : Forces 13 101 12 [1,4,0,7,11,0,8,10,2,0,6,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step358614 : Forces 13 101 14 [1,4,0,7,0,11,8,10,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358615 : Forces 13 101 14 [1,4,13,7,0,11,8,10,2,0,6,3] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step358616 : Forces 13 101 14 [1,4,0,7,13,11,8,10,2,0,6,3] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step358617 : Forces 13 101 14 [1,4,0,7,0,11,8,10,2,13,6,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step269560 : Forces 13 101 13 [1,4,0,7,0,11,8,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step358614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358615⟩, True.intro⟩, step358616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181745 : Forces 13 101 12 [1,4,0,7,0,11,8,10,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step269560
  decide +kernel

theorem step181746 : Forces 13 101 12 [1,4,0,7,0,0,8,10,2,11,6,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step113903 : Forces 13 101 11 [1,4,0,7,0,0,8,10,2,0,6,3] [] Required := by
  refine splitGap ?_ step181742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181743⟩, True.intro⟩, step181744⟩, step181745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113904 : Forces 13 101 11 [1,4,0,7,0,0,8,0,2,10,6,3] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step61220 : Forces 13 101 10 [1,4,0,7,0,0,8,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113900⟩, True.intro⟩, step113901⟩, step113902⟩, True.intro⟩, step113903⟩, True.intro⟩, step113904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28673 : Forces 13 101 9 [1,4,0,7,0,0,8,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61220
  decide +kernel

theorem step28674 : Forces 13 101 9 [1,4,0,7,0,0,0,8,2,0,6,3] [] Required := by
  refine priced 9997 [(357,p 0x32629231482a9a6394834518828c2),(714,p 0x32629231482699e31482c518828c2),(1072,p 0x1e318c)] ?_
  decide +kernel

theorem step28675 : Forces 13 101 9 [1,4,0,7,0,0,0,0,2,8,6,3] [] Required := by
  refine priced 3 [(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step13107 : Forces 13 101 8 [1,4,0,7,0,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step28669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28670⟩, True.intro⟩, step28671⟩, step28672⟩, step28673⟩, step28674⟩, True.intro⟩, step28675⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
