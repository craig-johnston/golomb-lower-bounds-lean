import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23642 : Forces 13 101 9 [1,2,0,0,0,5,0,0,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23643 : Forces 13 101 9 [1,2,8,0,0,5,0,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step52860 : Forces 13 101 10 [1,2,0,8,0,5,0,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52861 : Forces 13 101 10 [1,2,9,8,0,5,0,0,7,0,6,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step169568 : Forces 13 101 12 [1,2,0,8,9,5,0,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step169569 : Forces 13 101 12 [1,2,11,8,9,5,0,0,7,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step257113 : Forces 13 101 13 [1,2,0,8,9,5,11,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257114 : Forces 13 101 13 [1,2,12,8,9,5,11,0,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step257115 : Forces 13 101 13 [1,2,0,8,9,5,11,12,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257116 : Forces 13 101 13 [1,2,0,8,9,5,11,0,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step169570 : Forces 13 101 12 [1,2,0,8,9,5,11,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257115⟩, True.intro⟩, step257116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257117 : Forces 13 101 13 [1,2,0,8,9,5,0,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step257118 : Forces 13 101 13 [1,2,12,8,9,5,0,11,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step257119 : Forces 13 101 13 [1,2,0,8,9,5,12,11,7,0,6,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step257120 : Forces 13 101 13 [1,2,0,8,9,5,0,11,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step169571 : Forces 13 101 12 [1,2,0,8,9,5,0,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step257117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257119⟩, True.intro⟩, True.intro⟩, step257120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169572 : Forces 13 101 12 [1,2,0,8,9,5,0,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step103807 : Forces 13 101 11 [1,2,0,8,9,5,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169570⟩, step169571⟩, True.intro⟩, step169572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52862 : Forces 13 101 10 [1,2,0,8,9,5,0,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103807
  decide +kernel

theorem step169573 : Forces 13 101 12 [1,2,0,8,0,5,9,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step169574 : Forces 13 101 12 [1,2,11,8,0,5,9,0,7,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step257121 : Forces 13 101 13 [1,2,0,8,11,5,9,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257122 : Forces 13 101 13 [1,2,12,8,11,5,9,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257123 : Forces 13 101 13 [1,2,0,8,11,5,9,12,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step257124 : Forces 13 101 13 [1,2,0,8,11,5,9,0,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step169575 : Forces 13 101 12 [1,2,0,8,11,5,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257123⟩, True.intro⟩, step257124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257125 : Forces 13 101 13 [1,2,0,8,0,5,9,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257126 : Forces 13 101 13 [1,2,12,8,0,5,9,11,7,0,6,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step257127 : Forces 13 101 13 [1,2,0,8,12,5,9,11,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step257128 : Forces 13 101 13 [1,2,0,8,0,5,9,11,7,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step169576 : Forces 13 101 12 [1,2,0,8,0,5,9,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step257125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257126⟩, True.intro⟩, step257127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257129 : Forces 13 101 13 [1,2,0,8,0,5,9,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257130 : Forces 13 101 13 [1,2,12,8,0,5,9,0,7,11,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257131 : Forces 13 101 13 [1,2,0,8,12,5,9,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step257132 : Forces 13 101 13 [1,2,0,8,0,5,9,12,7,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step169577 : Forces 13 101 12 [1,2,0,8,0,5,9,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step257129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257130⟩, True.intro⟩, step257131⟩, True.intro⟩, True.intro⟩, step257132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103808 : Forces 13 101 11 [1,2,0,8,0,5,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169574⟩, True.intro⟩, step169575⟩, True.intro⟩, True.intro⟩, step169576⟩, True.intro⟩, step169577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52863 : Forces 13 101 10 [1,2,0,8,0,5,9,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103808
  decide +kernel

theorem step169578 : Forces 13 101 12 [1,2,0,8,0,5,0,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step257133 : Forces 13 101 13 [1,2,11,8,0,5,0,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step257134 : Forces 13 101 13 [1,2,11,8,12,5,0,9,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step257135 : Forces 13 101 13 [1,2,11,8,0,5,12,9,7,0,6,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step257136 : Forces 13 101 13 [1,2,11,8,0,5,0,9,7,12,6,4] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step169579 : Forces 13 101 12 [1,2,11,8,0,5,0,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step257133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257134⟩, True.intro⟩, step257135⟩, True.intro⟩, True.intro⟩, step257136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169580 : Forces 13 101 12 [1,2,0,8,11,5,0,9,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step169581 : Forces 13 101 12 [1,2,0,8,0,5,11,9,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step169582 : Forces 13 101 12 [1,2,0,8,0,5,0,9,7,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step103809 : Forces 13 101 11 [1,2,0,8,0,5,0,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step169578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169579⟩, True.intro⟩, step169580⟩, True.intro⟩, step169581⟩, True.intro⟩, True.intro⟩, step169582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52864 : Forces 13 101 10 [1,2,0,8,0,5,0,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103809
  decide +kernel

theorem step169583 : Forces 13 101 12 [1,2,0,8,0,5,0,0,7,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step169584 : Forces 13 101 12 [1,2,11,8,0,5,0,0,7,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step169585 : Forces 13 101 12 [1,2,0,8,11,5,0,0,7,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step169586 : Forces 13 101 12 [1,2,0,8,0,5,11,0,7,9,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step169587 : Forces 13 101 12 [1,2,0,8,0,5,0,11,7,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step103810 : Forces 13 101 11 [1,2,0,8,0,5,0,0,7,9,6,4] [] Required := by
  refine splitGap ?_ step169583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169584⟩, True.intro⟩, step169585⟩, True.intro⟩, step169586⟩, step169587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52865 : Forces 13 101 10 [1,2,0,8,0,5,0,0,7,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103810
  decide +kernel

theorem step23644 : Forces 13 101 9 [1,2,0,8,0,5,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step52860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52861⟩, True.intro⟩, step52862⟩, True.intro⟩, step52863⟩, step52864⟩, True.intro⟩, step52865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52866 : Forces 13 101 10 [1,2,0,0,8,5,0,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52867 : Forces 13 101 10 [1,2,9,0,8,5,0,0,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step169588 : Forces 13 101 12 [1,2,0,9,8,5,0,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step169589 : Forces 13 101 12 [1,2,11,9,8,5,0,0,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step257137 : Forces 13 101 13 [1,2,0,9,8,5,11,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257138 : Forces 13 101 13 [1,2,12,9,8,5,11,0,7,0,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step257139 : Forces 13 101 13 [1,2,0,9,8,5,11,12,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257140 : Forces 13 101 13 [1,2,0,9,8,5,11,0,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step169590 : Forces 13 101 12 [1,2,0,9,8,5,11,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257139⟩, True.intro⟩, step257140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257141 : Forces 13 101 13 [1,2,0,9,8,5,0,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step257142 : Forces 13 101 13 [1,2,12,9,8,5,0,11,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step257143 : Forces 13 101 13 [1,2,0,9,8,5,12,11,7,0,6,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step257144 : Forces 13 101 13 [1,2,0,9,8,5,0,11,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step169591 : Forces 13 101 12 [1,2,0,9,8,5,0,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step257141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257143⟩, True.intro⟩, True.intro⟩, step257144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169592 : Forces 13 101 12 [1,2,0,9,8,5,0,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step103811 : Forces 13 101 11 [1,2,0,9,8,5,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169590⟩, step169591⟩, True.intro⟩, step169592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52868 : Forces 13 101 10 [1,2,0,9,8,5,0,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103811
  decide +kernel

theorem step169593 : Forces 13 101 12 [1,2,0,0,8,5,9,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169594 : Forces 13 101 12 [1,2,11,0,8,5,9,0,7,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step257145 : Forces 13 101 13 [1,2,0,11,8,5,9,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257146 : Forces 13 101 13 [1,2,12,11,8,5,9,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257147 : Forces 13 101 13 [1,2,0,11,8,5,9,12,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step257148 : Forces 13 101 13 [1,2,0,11,8,5,9,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169595 : Forces 13 101 12 [1,2,0,11,8,5,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257147⟩, True.intro⟩, step257148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257149 : Forces 13 101 13 [1,2,0,0,8,5,9,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step257150 : Forces 13 101 13 [1,2,12,0,8,5,9,11,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257151 : Forces 13 101 13 [1,2,0,12,8,5,9,11,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step257152 : Forces 13 101 13 [1,2,0,0,8,5,9,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169596 : Forces 13 101 12 [1,2,0,0,8,5,9,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step257149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257150⟩, step257151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257153 : Forces 13 101 13 [1,2,0,0,8,5,9,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step257154 : Forces 13 101 13 [1,2,12,0,8,5,9,0,7,11,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step432516 : Forces 13 101 16 [1,2,0,12,8,5,9,0,7,11,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step432517 : Forces 13 101 16 [1,2,15,12,8,5,9,0,7,11,6,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step432518 : Forces 13 101 16 [1,2,0,12,8,5,9,15,7,11,6,4] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step404635 : Forces 13 101 15 [1,2,0,12,8,5,9,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step432516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350581 : Forces 13 101 14 [1,2,0,12,8,5,9,0,7,11,6,4] [] Required := by
  refine advance 5 7 ?_ step404635
  decide +kernel

theorem step257155 : Forces 13 101 13 [1,2,0,12,8,5,9,0,7,11,6,4] [] Required := by
  refine advance 4 6 ?_ step350581
  decide +kernel

theorem step257156 : Forces 13 101 13 [1,2,0,0,8,5,9,12,7,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step169597 : Forces 13 101 12 [1,2,0,0,8,5,9,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step257153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257154⟩, step257155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103812 : Forces 13 101 11 [1,2,0,0,8,5,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169594⟩, step169595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169596⟩, True.intro⟩, step169597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52869 : Forces 13 101 10 [1,2,0,0,8,5,9,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103812
  decide +kernel

theorem step169598 : Forces 13 101 12 [1,2,0,0,8,5,0,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169599 : Forces 13 101 12 [1,2,11,0,8,5,0,9,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step257157 : Forces 13 101 13 [1,2,0,11,8,5,0,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step257158 : Forces 13 101 13 [1,2,12,11,8,5,0,9,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step257159 : Forces 13 101 13 [1,2,0,11,8,5,12,9,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257160 : Forces 13 101 13 [1,2,0,11,8,5,0,9,7,12,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step169600 : Forces 13 101 12 [1,2,0,11,8,5,0,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step257157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257159⟩, True.intro⟩, True.intro⟩, step257160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169601 : Forces 13 101 12 [1,2,0,0,8,5,11,9,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step257161 : Forces 13 101 13 [1,2,0,0,8,5,0,9,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step257162 : Forces 13 101 13 [1,2,12,0,8,5,0,9,7,11,6,4] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step404636 : Forces 13 101 15 [1,2,0,12,8,5,0,9,7,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step404637 : Forces 13 101 15 [1,2,14,12,8,5,0,9,7,11,6,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step404638 : Forces 13 101 15 [1,2,0,12,8,5,14,9,7,11,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step350582 : Forces 13 101 14 [1,2,0,12,8,5,0,9,7,11,6,4] [] Required := by
  refine splitGap ?_ step404636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257163 : Forces 13 101 13 [1,2,0,12,8,5,0,9,7,11,6,4] [] Required := by
  refine advance 4 6 ?_ step350582
  decide +kernel

theorem step257164 : Forces 13 101 13 [1,2,0,0,8,5,12,9,7,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step169602 : Forces 13 101 12 [1,2,0,0,8,5,0,9,7,11,6,4] [] Required := by
  refine splitGap ?_ step257161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257162⟩, step257163⟩, True.intro⟩, True.intro⟩, step257164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103813 : Forces 13 101 11 [1,2,0,0,8,5,0,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step169598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169599⟩, step169600⟩, True.intro⟩, True.intro⟩, step169601⟩, True.intro⟩, True.intro⟩, step169602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52870 : Forces 13 101 10 [1,2,0,0,8,5,0,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103813
  decide +kernel

theorem step52871 : Forces 13 101 10 [1,2,0,0,8,5,0,0,7,9,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step23645 : Forces 13 101 9 [1,2,0,0,8,5,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step52866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52867⟩, step52868⟩, True.intro⟩, True.intro⟩, step52869⟩, step52870⟩, True.intro⟩, step52871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52872 : Forces 13 101 10 [1,2,0,0,0,5,8,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step52873 : Forces 13 101 10 [1,2,9,0,0,5,8,0,7,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e58841842082102),(2,p 0x529421081a2108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step169603 : Forces 13 101 12 [1,2,0,9,0,5,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step169604 : Forces 13 101 12 [1,2,11,9,0,5,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step257165 : Forces 13 101 13 [1,2,0,9,11,5,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257166 : Forces 13 101 13 [1,2,12,9,11,5,8,0,7,0,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step257167 : Forces 13 101 13 [1,2,0,9,11,5,8,12,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step257168 : Forces 13 101 13 [1,2,0,9,11,5,8,0,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step169605 : Forces 13 101 12 [1,2,0,9,11,5,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257167⟩, True.intro⟩, step257168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257169 : Forces 13 101 13 [1,2,0,9,0,5,8,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257170 : Forces 13 101 13 [1,2,12,9,0,5,8,11,7,0,6,4] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step257171 : Forces 13 101 13 [1,2,0,9,12,5,8,11,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257172 : Forces 13 101 13 [1,2,0,9,0,5,8,11,7,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step169606 : Forces 13 101 12 [1,2,0,9,0,5,8,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step257169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257170⟩, True.intro⟩, step257171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257173 : Forces 13 101 13 [1,2,0,9,0,5,8,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257174 : Forces 13 101 13 [1,2,12,9,0,5,8,0,7,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step257175 : Forces 13 101 13 [1,2,0,9,12,5,8,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step257176 : Forces 13 101 13 [1,2,0,9,0,5,8,12,7,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step169607 : Forces 13 101 12 [1,2,0,9,0,5,8,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step257173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257174⟩, True.intro⟩, step257175⟩, True.intro⟩, True.intro⟩, step257176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103814 : Forces 13 101 11 [1,2,0,9,0,5,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169604⟩, True.intro⟩, step169605⟩, True.intro⟩, True.intro⟩, step169606⟩, True.intro⟩, step169607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52874 : Forces 13 101 10 [1,2,0,9,0,5,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103814
  decide +kernel

theorem step169608 : Forces 13 101 12 [1,2,0,0,9,5,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169609 : Forces 13 101 12 [1,2,11,0,9,5,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step257177 : Forces 13 101 13 [1,2,0,11,9,5,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257178 : Forces 13 101 13 [1,2,12,11,9,5,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step257179 : Forces 13 101 13 [1,2,0,11,9,5,8,12,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step257180 : Forces 13 101 13 [1,2,0,11,9,5,8,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169610 : Forces 13 101 12 [1,2,0,11,9,5,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257179⟩, True.intro⟩, step257180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257181 : Forces 13 101 13 [1,2,0,0,9,5,8,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step257182 : Forces 13 101 13 [1,2,12,0,9,5,8,11,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step257183 : Forces 13 101 13 [1,2,0,12,9,5,8,11,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257184 : Forces 13 101 13 [1,2,0,0,9,5,8,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169611 : Forces 13 101 12 [1,2,0,0,9,5,8,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step257181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257182⟩, step257183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257185 : Forces 13 101 13 [1,2,0,0,9,5,8,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step257186 : Forces 13 101 13 [1,2,12,0,9,5,8,0,7,11,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step257187 : Forces 13 101 13 [1,2,0,12,9,5,8,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step257188 : Forces 13 101 13 [1,2,0,0,9,5,8,12,7,11,6,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step169612 : Forces 13 101 12 [1,2,0,0,9,5,8,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step257185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257186⟩, step257187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103815 : Forces 13 101 11 [1,2,0,0,9,5,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169609⟩, step169610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169611⟩, True.intro⟩, step169612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52875 : Forces 13 101 10 [1,2,0,0,9,5,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103815
  decide +kernel

theorem step169613 : Forces 13 101 12 [1,2,0,0,0,5,8,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step169614 : Forces 13 101 12 [1,2,11,0,0,5,8,9,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step257189 : Forces 13 101 13 [1,2,0,11,0,5,8,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257190 : Forces 13 101 13 [1,2,12,11,0,5,8,9,7,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d491a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step257191 : Forces 13 101 13 [1,2,0,11,12,5,8,9,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step257192 : Forces 13 101 13 [1,2,0,11,0,5,8,9,7,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169615 : Forces 13 101 12 [1,2,0,11,0,5,8,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step257189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257190⟩, True.intro⟩, step257191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169616 : Forces 13 101 12 [1,2,0,0,11,5,8,9,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step169617 : Forces 13 101 12 [1,2,0,0,0,5,8,9,7,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103816 : Forces 13 101 11 [1,2,0,0,0,5,8,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step169613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169614⟩, step169615⟩, step169616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52876 : Forces 13 101 10 [1,2,0,0,0,5,8,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103816
  decide +kernel

theorem step52877 : Forces 13 101 10 [1,2,0,0,0,5,8,0,7,9,6,4] [] Required := by
  refine priced 10000 [(1333,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cd1c318818c2)] ?_
  decide +kernel

theorem step23646 : Forces 13 101 9 [1,2,0,0,0,5,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step52872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52873⟩, step52874⟩, step52875⟩, True.intro⟩, True.intro⟩, step52876⟩, True.intro⟩, step52877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52878 : Forces 13 101 10 [1,2,0,0,0,5,0,8,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52879 : Forces 13 101 10 [1,2,9,0,0,5,0,8,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step169618 : Forces 13 101 12 [1,2,0,9,0,5,0,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step257193 : Forces 13 101 13 [1,2,11,9,0,5,0,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step257194 : Forces 13 101 13 [1,2,11,9,12,5,0,8,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step257195 : Forces 13 101 13 [1,2,11,9,0,5,12,8,7,0,6,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step257196 : Forces 13 101 13 [1,2,11,9,0,5,0,8,7,12,6,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step169619 : Forces 13 101 12 [1,2,11,9,0,5,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step257193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257194⟩, True.intro⟩, step257195⟩, True.intro⟩, True.intro⟩, step257196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257197 : Forces 13 101 13 [1,2,0,9,11,5,0,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step257198 : Forces 13 101 13 [1,2,12,9,11,5,0,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257199 : Forces 13 101 13 [1,2,0,9,11,5,12,8,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step257200 : Forces 13 101 13 [1,2,0,9,11,5,0,8,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step169620 : Forces 13 101 12 [1,2,0,9,11,5,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step257197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257199⟩, True.intro⟩, True.intro⟩, step257200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257201 : Forces 13 101 13 [1,2,0,9,0,5,11,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257202 : Forces 13 101 13 [1,2,12,9,0,5,11,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257203 : Forces 13 101 13 [1,2,0,9,12,5,11,8,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257204 : Forces 13 101 13 [1,2,0,9,0,5,11,8,7,12,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step169621 : Forces 13 101 12 [1,2,0,9,0,5,11,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step257201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257202⟩, True.intro⟩, step257203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169622 : Forces 13 101 12 [1,2,0,9,0,5,0,8,7,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step103817 : Forces 13 101 11 [1,2,0,9,0,5,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step169618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169619⟩, True.intro⟩, step169620⟩, True.intro⟩, step169621⟩, True.intro⟩, True.intro⟩, step169622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52880 : Forces 13 101 10 [1,2,0,9,0,5,0,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103817
  decide +kernel

theorem step169623 : Forces 13 101 12 [1,2,0,0,9,5,0,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169624 : Forces 13 101 12 [1,2,11,0,9,5,0,8,7,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step257205 : Forces 13 101 13 [1,2,0,11,9,5,0,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step257206 : Forces 13 101 13 [1,2,12,11,9,5,0,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257207 : Forces 13 101 13 [1,2,0,11,9,5,12,8,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step257208 : Forces 13 101 13 [1,2,0,11,9,5,0,8,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step169625 : Forces 13 101 12 [1,2,0,11,9,5,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step257205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257207⟩, True.intro⟩, True.intro⟩, step257208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257209 : Forces 13 101 13 [1,2,0,0,9,5,11,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step257210 : Forces 13 101 13 [1,2,12,0,9,5,11,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257211 : Forces 13 101 13 [1,2,0,12,9,5,11,8,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257212 : Forces 13 101 13 [1,2,0,0,9,5,11,8,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step169626 : Forces 13 101 12 [1,2,0,0,9,5,11,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step257209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257210⟩, step257211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257213 : Forces 13 101 13 [1,2,0,0,9,5,0,8,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step257214 : Forces 13 101 13 [1,2,12,0,9,5,0,8,7,11,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257215 : Forces 13 101 13 [1,2,0,12,9,5,0,8,7,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step257216 : Forces 13 101 13 [1,2,0,0,9,5,12,8,7,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step169627 : Forces 13 101 12 [1,2,0,0,9,5,0,8,7,11,6,4] [] Required := by
  refine splitGap ?_ step257213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257214⟩, step257215⟩, True.intro⟩, True.intro⟩, step257216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103818 : Forces 13 101 11 [1,2,0,0,9,5,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step169623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169624⟩, step169625⟩, True.intro⟩, True.intro⟩, step169626⟩, True.intro⟩, True.intro⟩, step169627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52881 : Forces 13 101 10 [1,2,0,0,9,5,0,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103818
  decide +kernel

theorem step169628 : Forces 13 101 12 [1,2,0,0,0,5,9,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step169629 : Forces 13 101 12 [1,2,11,0,0,5,9,8,7,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step257217 : Forces 13 101 13 [1,2,0,11,0,5,9,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257218 : Forces 13 101 13 [1,2,12,11,0,5,9,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257219 : Forces 13 101 13 [1,2,0,11,12,5,9,8,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step257220 : Forces 13 101 13 [1,2,0,11,0,5,9,8,7,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169630 : Forces 13 101 12 [1,2,0,11,0,5,9,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step257217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257218⟩, True.intro⟩, step257219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257221 : Forces 13 101 13 [1,2,0,0,11,5,9,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step257222 : Forces 13 101 13 [1,2,12,0,11,5,9,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257223 : Forces 13 101 13 [1,2,0,12,11,5,9,8,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257224 : Forces 13 101 13 [1,2,0,0,11,5,9,8,7,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169631 : Forces 13 101 12 [1,2,0,0,11,5,9,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step257221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257222⟩, step257223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169632 : Forces 13 101 12 [1,2,0,0,0,5,9,8,7,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103819 : Forces 13 101 11 [1,2,0,0,0,5,9,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step169628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169629⟩, step169630⟩, step169631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52882 : Forces 13 101 10 [1,2,0,0,0,5,9,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103819
  decide +kernel

theorem step52883 : Forces 13 101 10 [1,2,0,0,0,5,0,8,7,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23647 : Forces 13 101 9 [1,2,0,0,0,5,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step52878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52879⟩, step52880⟩, step52881⟩, True.intro⟩, step52882⟩, True.intro⟩, True.intro⟩, step52883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23648 : Forces 13 101 9 [1,2,0,0,0,5,0,0,7,8,6,4] [] Required := by
  refine priced 10000 [(417,p 0xba641cc3cd24418820c2),(833,p 0xaa641cc3cd24418820c2),(417,p 0x9a239cc3cd1c318818c2),(416,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step10827 : Forces 13 101 8 [1,2,0,0,0,5,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step23642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23643⟩, step23644⟩, step23645⟩, True.intro⟩, step23646⟩, step23647⟩, True.intro⟩, step23648⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
