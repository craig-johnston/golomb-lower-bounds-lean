import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44227 : Forces 13 101 9 [2,1,0,0,0,7,0,0,6,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44228 : Forces 13 101 9 [2,1,8,0,0,7,0,0,6,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154752 : Forces 13 101 11 [2,1,0,8,0,7,0,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154753 : Forces 13 101 11 [2,1,10,8,0,7,0,0,6,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step236615 : Forces 13 101 12 [2,1,0,8,10,7,0,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step236616 : Forces 13 101 12 [2,1,11,8,10,7,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step236617 : Forces 13 101 12 [2,1,0,8,10,7,11,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step236618 : Forces 13 101 12 [2,1,0,8,10,7,0,11,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step236619 : Forces 13 101 12 [2,1,0,8,10,7,0,0,6,11,4,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154754 : Forces 13 101 11 [2,1,0,8,10,7,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236617⟩, step236618⟩, True.intro⟩, step236619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236620 : Forces 13 101 12 [2,1,0,8,0,7,10,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236621 : Forces 13 101 12 [2,1,11,8,0,7,10,0,6,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step332188 : Forces 13 101 13 [2,1,0,8,11,7,10,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332189 : Forces 13 101 13 [2,1,12,8,11,7,10,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step332190 : Forces 13 101 13 [2,1,0,8,11,7,10,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step332191 : Forces 13 101 13 [2,1,0,8,11,7,10,0,6,12,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step236622 : Forces 13 101 12 [2,1,0,8,11,7,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332190⟩, True.intro⟩, step332191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236623 : Forces 13 101 12 [2,1,0,8,0,7,10,11,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step236624 : Forces 13 101 12 [2,1,0,8,0,7,10,0,6,11,4,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step154755 : Forces 13 101 11 [2,1,0,8,0,7,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236621⟩, True.intro⟩, step236622⟩, True.intro⟩, True.intro⟩, step236623⟩, True.intro⟩, step236624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236625 : Forces 13 101 12 [2,1,0,8,0,7,0,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236626 : Forces 13 101 12 [2,1,11,8,0,7,0,10,6,0,4,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step236627 : Forces 13 101 12 [2,1,0,8,11,7,0,10,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332192 : Forces 13 101 13 [2,1,0,8,0,7,11,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332193 : Forces 13 101 13 [2,1,12,8,0,7,11,10,6,0,4,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step332194 : Forces 13 101 13 [2,1,0,8,12,7,11,10,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step332195 : Forces 13 101 13 [2,1,0,8,0,7,11,10,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step236628 : Forces 13 101 12 [2,1,0,8,0,7,11,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step332192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332193⟩, True.intro⟩, step332194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236629 : Forces 13 101 12 [2,1,0,8,0,7,0,10,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154756 : Forces 13 101 11 [2,1,0,8,0,7,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step236625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236626⟩, True.intro⟩, step236627⟩, True.intro⟩, step236628⟩, True.intro⟩, True.intro⟩, step236629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154757 : Forces 13 101 11 [2,1,0,8,0,7,0,0,6,10,4,5] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e394824418820c2),(417,p 0x4d11ce61a314824418820c2)] ?_
  decide +kernel

theorem step91244 : Forces 13 101 10 [2,1,0,8,0,7,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step154752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154753⟩, True.intro⟩, step154754⟩, True.intro⟩, step154755⟩, step154756⟩, True.intro⟩, step154757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44229 : Forces 13 101 9 [2,1,0,8,0,7,0,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91244
  decide +kernel

theorem step154758 : Forces 13 101 11 [2,1,0,0,8,7,0,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step154759 : Forces 13 101 11 [2,1,10,0,8,7,0,0,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step236630 : Forces 13 101 12 [2,1,0,10,8,7,0,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step236631 : Forces 13 101 12 [2,1,11,10,8,7,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step236632 : Forces 13 101 12 [2,1,0,10,8,7,11,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step236633 : Forces 13 101 12 [2,1,0,10,8,7,0,11,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step236634 : Forces 13 101 12 [2,1,0,10,8,7,0,0,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154760 : Forces 13 101 11 [2,1,0,10,8,7,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236632⟩, step236633⟩, True.intro⟩, step236634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236635 : Forces 13 101 12 [2,1,0,0,8,7,10,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236636 : Forces 13 101 12 [2,1,11,0,8,7,10,0,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step332196 : Forces 13 101 13 [2,1,0,11,8,7,10,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332197 : Forces 13 101 13 [2,1,12,11,8,7,10,0,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332198 : Forces 13 101 13 [2,1,0,11,8,7,10,12,6,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step395649 : Forces 13 101 14 [2,1,0,11,8,7,10,0,6,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step395650 : Forces 13 101 14 [2,1,13,11,8,7,10,0,6,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step395651 : Forces 13 101 14 [2,1,0,11,8,7,10,13,6,12,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step332199 : Forces 13 101 13 [2,1,0,11,8,7,10,0,6,12,4,5] [] Required := by
  refine splitGap ?_ step395649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236637 : Forces 13 101 12 [2,1,0,11,8,7,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332198⟩, True.intro⟩, step332199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236638 : Forces 13 101 12 [2,1,0,0,8,7,10,11,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step236639 : Forces 13 101 12 [2,1,0,0,8,7,10,0,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154761 : Forces 13 101 11 [2,1,0,0,8,7,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236636⟩, step236637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236638⟩, True.intro⟩, step236639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236640 : Forces 13 101 12 [2,1,0,0,8,7,0,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step236641 : Forces 13 101 12 [2,1,11,0,8,7,0,10,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step236642 : Forces 13 101 12 [2,1,0,11,8,7,0,10,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332200 : Forces 13 101 13 [2,1,0,0,8,7,11,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332201 : Forces 13 101 13 [2,1,12,0,8,7,11,10,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332202 : Forces 13 101 13 [2,1,0,12,8,7,11,10,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step332203 : Forces 13 101 13 [2,1,0,0,8,7,11,10,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step236643 : Forces 13 101 12 [2,1,0,0,8,7,11,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step332200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332201⟩, step332202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236644 : Forces 13 101 12 [2,1,0,0,8,7,0,10,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154762 : Forces 13 101 11 [2,1,0,0,8,7,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step236640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236641⟩, step236642⟩, True.intro⟩, True.intro⟩, step236643⟩, True.intro⟩, True.intro⟩, step236644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154763 : Forces 13 101 11 [2,1,0,0,8,7,0,0,6,10,4,5] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step91245 : Forces 13 101 10 [2,1,0,0,8,7,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step154758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154759⟩, step154760⟩, True.intro⟩, True.intro⟩, step154761⟩, step154762⟩, True.intro⟩, step154763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44230 : Forces 13 101 9 [2,1,0,0,8,7,0,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91245
  decide +kernel

theorem step154764 : Forces 13 101 11 [2,1,0,0,0,7,8,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step154765 : Forces 13 101 11 [2,1,10,0,0,7,8,0,6,0,4,5] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step236645 : Forces 13 101 12 [2,1,0,10,0,7,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236646 : Forces 13 101 12 [2,1,11,10,0,7,8,0,6,0,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step332204 : Forces 13 101 13 [2,1,0,10,11,7,8,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332205 : Forces 13 101 13 [2,1,12,10,11,7,8,0,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step332206 : Forces 13 101 13 [2,1,0,10,11,7,8,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step332207 : Forces 13 101 13 [2,1,0,10,11,7,8,0,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236647 : Forces 13 101 12 [2,1,0,10,11,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332206⟩, True.intro⟩, step332207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332208 : Forces 13 101 13 [2,1,0,10,0,7,8,11,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332209 : Forces 13 101 13 [2,1,12,10,0,7,8,11,6,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step332210 : Forces 13 101 13 [2,1,0,10,12,7,8,11,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step332211 : Forces 13 101 13 [2,1,0,10,0,7,8,11,6,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step236648 : Forces 13 101 12 [2,1,0,10,0,7,8,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step332208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332209⟩, True.intro⟩, step332210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236649 : Forces 13 101 12 [2,1,0,10,0,7,8,0,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154766 : Forces 13 101 11 [2,1,0,10,0,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236646⟩, True.intro⟩, step236647⟩, True.intro⟩, True.intro⟩, step236648⟩, True.intro⟩, step236649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236650 : Forces 13 101 12 [2,1,0,0,10,7,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236651 : Forces 13 101 12 [2,1,11,0,10,7,8,0,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step332212 : Forces 13 101 13 [2,1,0,11,10,7,8,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332213 : Forces 13 101 13 [2,1,12,11,10,7,8,0,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step395652 : Forces 13 101 14 [2,1,0,11,10,7,8,12,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395653 : Forces 13 101 14 [2,1,13,11,10,7,8,12,6,0,4,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step395654 : Forces 13 101 14 [2,1,0,11,10,7,8,12,6,13,4,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step332214 : Forces 13 101 13 [2,1,0,11,10,7,8,12,6,0,4,5] [] Required := by
  refine splitGap ?_ step395652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332215 : Forces 13 101 13 [2,1,0,11,10,7,8,0,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236652 : Forces 13 101 12 [2,1,0,11,10,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332214⟩, True.intro⟩, step332215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236653 : Forces 13 101 12 [2,1,0,0,10,7,8,11,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step236654 : Forces 13 101 12 [2,1,0,0,10,7,8,0,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154767 : Forces 13 101 11 [2,1,0,0,10,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236651⟩, step236652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236653⟩, True.intro⟩, step236654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236655 : Forces 13 101 12 [2,1,0,0,0,7,8,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236656 : Forces 13 101 12 [2,1,11,0,0,7,8,10,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step332216 : Forces 13 101 13 [2,1,0,11,0,7,8,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332217 : Forces 13 101 13 [2,1,12,11,0,7,8,10,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step395655 : Forces 13 101 14 [2,1,0,11,12,7,8,10,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395656 : Forces 13 101 14 [2,1,13,11,12,7,8,10,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step395657 : Forces 13 101 14 [2,1,0,11,12,7,8,10,6,13,4,5] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step332218 : Forces 13 101 13 [2,1,0,11,12,7,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step395655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332219 : Forces 13 101 13 [2,1,0,11,0,7,8,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step236657 : Forces 13 101 12 [2,1,0,11,0,7,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step332216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332217⟩, True.intro⟩, step332218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236658 : Forces 13 101 12 [2,1,0,0,11,7,8,10,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step236659 : Forces 13 101 12 [2,1,0,0,0,7,8,10,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154768 : Forces 13 101 11 [2,1,0,0,0,7,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step236655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236656⟩, step236657⟩, step236658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154769 : Forces 13 101 11 [2,1,0,0,0,7,8,0,6,10,4,5] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step91246 : Forces 13 101 10 [2,1,0,0,0,7,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step154764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154765⟩, step154766⟩, step154767⟩, True.intro⟩, True.intro⟩, step154768⟩, True.intro⟩, step154769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44231 : Forces 13 101 9 [2,1,0,0,0,7,8,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91246
  decide +kernel

theorem step154770 : Forces 13 101 11 [2,1,0,0,0,7,0,8,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step154771 : Forces 13 101 11 [2,1,10,0,0,7,0,8,6,0,4,5] [] Required := by
  refine priced 20 [(1,p 0x19314916a41324e61e68a41852082102),(1,p 0x19314916a41324e61e68841842082102),(2,p 0x5a941ce71a2108),(4,p 0x1ce7162108)] ?_
  decide +kernel

theorem step236660 : Forces 13 101 12 [2,1,0,10,0,7,0,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236661 : Forces 13 101 12 [2,1,11,10,0,7,0,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step236662 : Forces 13 101 12 [2,1,0,10,11,7,0,8,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332220 : Forces 13 101 13 [2,1,0,10,0,7,11,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332221 : Forces 13 101 13 [2,1,12,10,0,7,11,8,6,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step332222 : Forces 13 101 13 [2,1,0,10,12,7,11,8,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step332223 : Forces 13 101 13 [2,1,0,10,0,7,11,8,6,12,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step236663 : Forces 13 101 12 [2,1,0,10,0,7,11,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step332220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332221⟩, True.intro⟩, step332222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236664 : Forces 13 101 12 [2,1,0,10,0,7,0,8,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154772 : Forces 13 101 11 [2,1,0,10,0,7,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step236660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236661⟩, True.intro⟩, step236662⟩, True.intro⟩, step236663⟩, True.intro⟩, True.intro⟩, step236664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236665 : Forces 13 101 12 [2,1,0,0,10,7,0,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step236666 : Forces 13 101 12 [2,1,11,0,10,7,0,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step236667 : Forces 13 101 12 [2,1,0,11,10,7,0,8,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332224 : Forces 13 101 13 [2,1,0,0,10,7,11,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332225 : Forces 13 101 13 [2,1,12,0,10,7,11,8,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step332226 : Forces 13 101 13 [2,1,0,12,10,7,11,8,6,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332227 : Forces 13 101 13 [2,1,0,0,10,7,11,8,6,12,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step236668 : Forces 13 101 12 [2,1,0,0,10,7,11,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step332224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332225⟩, step332226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236669 : Forces 13 101 12 [2,1,0,0,10,7,0,8,6,11,4,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154773 : Forces 13 101 11 [2,1,0,0,10,7,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step236665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236666⟩, step236667⟩, True.intro⟩, True.intro⟩, step236668⟩, True.intro⟩, True.intro⟩, step236669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236670 : Forces 13 101 12 [2,1,0,0,0,7,10,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236671 : Forces 13 101 12 [2,1,11,0,0,7,10,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step332228 : Forces 13 101 13 [2,1,0,11,0,7,10,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332229 : Forces 13 101 13 [2,1,12,11,0,7,10,8,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step332230 : Forces 13 101 13 [2,1,0,11,12,7,10,8,6,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step332231 : Forces 13 101 13 [2,1,0,11,0,7,10,8,6,12,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step236672 : Forces 13 101 12 [2,1,0,11,0,7,10,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step332228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332229⟩, True.intro⟩, step332230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236673 : Forces 13 101 12 [2,1,0,0,11,7,10,8,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step236674 : Forces 13 101 12 [2,1,0,0,0,7,10,8,6,11,4,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step154774 : Forces 13 101 11 [2,1,0,0,0,7,10,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step236670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236671⟩, step236672⟩, step236673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154775 : Forces 13 101 11 [2,1,0,0,0,7,0,8,6,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step91247 : Forces 13 101 10 [2,1,0,0,0,7,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step154770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154771⟩, step154772⟩, step154773⟩, True.intro⟩, step154774⟩, True.intro⟩, True.intro⟩, step154775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44232 : Forces 13 101 9 [2,1,0,0,0,7,0,8,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91247
  decide +kernel

theorem step44233 : Forces 13 101 9 [2,1,0,0,0,7,0,0,6,8,4,5] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19692 : Forces 13 101 8 [2,1,0,0,0,7,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step44227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44228⟩, step44229⟩, step44230⟩, True.intro⟩, step44231⟩, step44232⟩, True.intro⟩, step44233⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
