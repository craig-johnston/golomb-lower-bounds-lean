import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36202 : Forces 14 118 11 [1,4,0,0,0,8,0,0,3,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step36203 : Forces 14 118 11 [1,4,10,0,0,8,0,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step68637 : Forces 14 118 12 [1,4,0,10,0,8,0,0,3,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step68638 : Forces 14 118 12 [1,4,11,10,0,8,0,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114991 : Forces 14 118 13 [1,4,0,10,11,8,0,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step114992 : Forces 14 118 13 [1,4,12,10,11,8,0,0,3,0,6,7,2] [] Required := by
  refine priced 10002 [(80,p 0x1b354936a92730939439c8),(16,p 0x1b35492ea92730939439c8),(605,p 0x1b35492ea92730839439c8),(127,p 0xd98a4954c939839ca),(159,p 0xc96a4934c939839ca),(32,p 0x54a5249a639cc),(255,p 0xa5289a239cc)] ?_
  decide +kernel

theorem step168708 : Forces 14 118 15 [1,4,0,10,11,8,12,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168709 : Forces 14 118 15 [1,4,14,10,11,8,12,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step168710 : Forces 14 118 15 [1,4,0,10,11,8,12,14,3,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step168711 : Forces 14 118 15 [1,4,0,10,11,8,12,0,3,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step151209 : Forces 14 118 14 [1,4,0,10,11,8,12,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168710⟩, True.intro⟩, step168711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114993 : Forces 14 118 13 [1,4,0,10,11,8,12,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151209
  decide +kernel

theorem step114994 : Forces 14 118 13 [1,4,0,10,11,8,0,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114995 : Forces 14 118 13 [1,4,0,10,11,8,0,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68639 : Forces 14 118 12 [1,4,0,10,11,8,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step114991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114993⟩, step114994⟩, True.intro⟩, step114995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114996 : Forces 14 118 13 [1,4,0,10,0,8,11,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114997 : Forces 14 118 13 [1,4,12,10,0,8,11,0,3,0,6,7,2] [] Required := by
  refine priced 10000 [(588,p 0xd9aa495250712830f1ca40c51852882942),(1177,p 0xb96a49325071a2948),(588,p 0x9420294a)] ?_
  decide +kernel

theorem step168712 : Forces 14 118 15 [1,4,0,10,12,8,11,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168713 : Forces 14 118 15 [1,4,14,10,12,8,11,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step183477 : Forces 14 118 17 [1,4,0,10,12,8,11,14,3,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183478 : Forces 14 118 17 [1,4,16,10,12,8,11,14,3,0,6,7,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step183479 : Forces 14 118 17 [1,4,0,10,12,8,11,14,3,16,6,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177889 : Forces 14 118 16 [1,4,0,10,12,8,11,14,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step183477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168714 : Forces 14 118 15 [1,4,0,10,12,8,11,14,3,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177889
  decide +kernel

theorem step168715 : Forces 14 118 15 [1,4,0,10,12,8,11,0,3,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step151210 : Forces 14 118 14 [1,4,0,10,12,8,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168714⟩, True.intro⟩, step168715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114998 : Forces 14 118 13 [1,4,0,10,12,8,11,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151210
  decide +kernel

theorem step114999 : Forces 14 118 13 [1,4,0,10,0,8,11,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115000 : Forces 14 118 13 [1,4,0,10,0,8,11,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68640 : Forces 14 118 12 [1,4,0,10,0,8,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step114996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114997⟩, True.intro⟩, step114998⟩, True.intro⟩, True.intro⟩, step114999⟩, True.intro⟩, step115000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68641 : Forces 14 118 12 [1,4,0,10,0,8,0,11,3,0,6,7,2] [] Required := by
  refine priced 10000 [(333,p 0x1b354916a41324e61e394834518828c2),(667,p 0x1b354916a41324e61e31482c418820c2),(2000,p 0xe738529418c6),(667,p 0x739c294a)] ?_
  decide +kernel

theorem step68642 : Forces 14 118 12 [1,4,0,10,0,8,0,0,3,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36204 : Forces 14 118 11 [1,4,0,10,0,8,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step68637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68638⟩, True.intro⟩, step68639⟩, True.intro⟩, step68640⟩, step68641⟩, True.intro⟩, step68642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68643 : Forces 14 118 12 [1,4,0,0,10,8,0,0,3,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step68644 : Forces 14 118 12 [1,4,11,0,10,8,0,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step68645 : Forces 14 118 12 [1,4,0,11,10,8,0,0,3,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730939439c834518828c2)] ?_
  decide +kernel

theorem step115001 : Forces 14 118 13 [1,4,0,0,10,8,11,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115002 : Forces 14 118 13 [1,4,12,0,10,8,11,0,3,0,6,7,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524a92838941868a41852082902),(2,p 0x14a5094202108)] ?_
  decide +kernel

theorem step168716 : Forces 14 118 15 [1,4,0,12,10,8,11,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168717 : Forces 14 118 15 [1,4,14,12,10,8,11,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step183480 : Forces 14 118 17 [1,4,0,12,10,8,11,14,3,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183481 : Forces 14 118 17 [1,4,16,12,10,8,11,14,3,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step183482 : Forces 14 118 17 [1,4,0,12,10,8,11,14,3,16,6,7,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step177890 : Forces 14 118 16 [1,4,0,12,10,8,11,14,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step183480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168718 : Forces 14 118 15 [1,4,0,12,10,8,11,14,3,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177890
  decide +kernel

theorem step168719 : Forces 14 118 15 [1,4,0,12,10,8,11,0,3,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step151211 : Forces 14 118 14 [1,4,0,12,10,8,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168718⟩, True.intro⟩, step168719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115003 : Forces 14 118 13 [1,4,0,12,10,8,11,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151211
  decide +kernel

theorem step115004 : Forces 14 118 13 [1,4,0,0,10,8,11,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115005 : Forces 14 118 13 [1,4,0,0,10,8,11,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68646 : Forces 14 118 12 [1,4,0,0,10,8,11,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step115001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115002⟩, step115003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115004⟩, True.intro⟩, step115005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68647 : Forces 14 118 12 [1,4,0,0,10,8,0,11,3,0,6,7,2] [] Required := by
  refine priced 9997 [(714,p 0x1b35491aa41524e612728f34518828c2),(357,p 0x1529490e73891c318818c2),(1786,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step68648 : Forces 14 118 12 [1,4,0,0,10,8,0,0,3,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step36205 : Forces 14 118 11 [1,4,0,0,10,8,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step68643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68644⟩, step68645⟩, True.intro⟩, True.intro⟩, step68646⟩, step68647⟩, True.intro⟩, step68648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68649 : Forces 14 118 12 [1,4,0,0,0,8,10,0,3,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step68650 : Forces 14 118 12 [1,4,11,0,0,8,10,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115006 : Forces 14 118 13 [1,4,0,11,0,8,10,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115007 : Forces 14 118 13 [1,4,12,11,0,8,10,0,3,0,6,7,2] [] Required := by
  refine priced 10000 [(588,p 0xd9aa495250712830f1ca40c51852882942),(1177,p 0xb96a49325071a2948),(588,p 0x9420294a)] ?_
  decide +kernel

theorem step168720 : Forces 14 118 15 [1,4,0,11,12,8,10,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168721 : Forces 14 118 15 [1,4,14,11,12,8,10,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step183483 : Forces 14 118 17 [1,4,0,11,12,8,10,14,3,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183484 : Forces 14 118 17 [1,4,16,11,12,8,10,14,3,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step183485 : Forces 14 118 17 [1,4,0,11,12,8,10,14,3,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step177891 : Forces 14 118 16 [1,4,0,11,12,8,10,14,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step183483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168722 : Forces 14 118 15 [1,4,0,11,12,8,10,14,3,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177891
  decide +kernel

theorem step168723 : Forces 14 118 15 [1,4,0,11,12,8,10,0,3,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step151212 : Forces 14 118 14 [1,4,0,11,12,8,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168722⟩, True.intro⟩, step168723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115008 : Forces 14 118 13 [1,4,0,11,12,8,10,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151212
  decide +kernel

theorem step115009 : Forces 14 118 13 [1,4,0,11,0,8,10,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115010 : Forces 14 118 13 [1,4,0,11,0,8,10,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68651 : Forces 14 118 12 [1,4,0,11,0,8,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step115006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115007⟩, True.intro⟩, step115008⟩, True.intro⟩, True.intro⟩, step115009⟩, True.intro⟩, step115010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115011 : Forces 14 118 13 [1,4,0,0,11,8,10,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115012 : Forces 14 118 13 [1,4,12,0,11,8,10,0,3,0,6,7,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524a92838941868a41852082902),(2,p 0x14a5094202108)] ?_
  decide +kernel

theorem step168724 : Forces 14 118 15 [1,4,0,12,11,8,10,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168725 : Forces 14 118 15 [1,4,14,12,11,8,10,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step183486 : Forces 14 118 17 [1,4,0,12,11,8,10,14,3,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183487 : Forces 14 118 17 [1,4,16,12,11,8,10,14,3,0,6,7,2] [] Required := by
  refine collision 1 4 5 8 32 ?_
  decide +kernel

theorem step183488 : Forces 14 118 17 [1,4,0,12,11,8,10,14,3,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step177892 : Forces 14 118 16 [1,4,0,12,11,8,10,14,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step183486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168726 : Forces 14 118 15 [1,4,0,12,11,8,10,14,3,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177892
  decide +kernel

theorem step168727 : Forces 14 118 15 [1,4,0,12,11,8,10,0,3,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step151213 : Forces 14 118 14 [1,4,0,12,11,8,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168726⟩, True.intro⟩, step168727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115013 : Forces 14 118 13 [1,4,0,12,11,8,10,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151213
  decide +kernel

theorem step115014 : Forces 14 118 13 [1,4,0,0,11,8,10,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115015 : Forces 14 118 13 [1,4,0,0,11,8,10,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68652 : Forces 14 118 12 [1,4,0,0,11,8,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step115011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115012⟩, step115013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115014⟩, True.intro⟩, step115015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68653 : Forces 14 118 12 [1,4,0,0,0,8,10,11,3,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5245a903cd24418820c2),(4,p 0x59218c6)] ?_
  decide +kernel

theorem step68654 : Forces 14 118 12 [1,4,0,0,0,8,10,0,3,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step36206 : Forces 14 118 11 [1,4,0,0,0,8,10,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step68649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68650⟩, step68651⟩, step68652⟩, True.intro⟩, True.intro⟩, step68653⟩, True.intro⟩, step68654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36207 : Forces 14 118 11 [1,4,0,0,0,8,0,10,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step36208 : Forces 14 118 11 [1,4,0,0,0,8,0,0,3,10,6,7,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step19213 : Forces 14 118 10 [1,4,0,0,0,8,0,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step36202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36203⟩, step36204⟩, step36205⟩, True.intro⟩, step36206⟩, step36207⟩, True.intro⟩, step36208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10070 : Forces 14 118 9 [1,4,0,0,0,8,0,0,3,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step19213
  decide +kernel

theorem step36209 : Forces 14 118 11 [1,4,0,0,0,0,8,0,3,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step36210 : Forces 14 118 11 [1,4,10,0,0,0,8,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step68655 : Forces 14 118 12 [1,4,0,10,0,0,8,0,3,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step68656 : Forces 14 118 12 [1,4,11,10,0,0,8,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115016 : Forces 14 118 13 [1,4,0,10,11,0,8,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115017 : Forces 14 118 13 [1,4,12,10,11,0,8,0,3,0,6,7,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e4c73143988),(769,p 0xb94a49325071e398a),(385,p 0x2a52924c941c398c)] ?_
  decide +kernel

theorem step168728 : Forces 14 118 15 [1,4,0,10,11,12,8,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168729 : Forces 14 118 15 [1,4,14,10,11,12,8,0,3,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step183489 : Forces 14 118 17 [1,4,0,10,11,12,8,14,3,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183490 : Forces 14 118 17 [1,4,16,10,11,12,8,14,3,0,6,7,2] [] Required := by
  refine collision 2 5 5 9 37 ?_
  decide +kernel

theorem step183491 : Forces 14 118 17 [1,4,0,10,11,12,8,14,3,16,6,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177893 : Forces 14 118 16 [1,4,0,10,11,12,8,14,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step183489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168730 : Forces 14 118 15 [1,4,0,10,11,12,8,14,3,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177893
  decide +kernel

theorem step168731 : Forces 14 118 15 [1,4,0,10,11,12,8,0,3,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step151214 : Forces 14 118 14 [1,4,0,10,11,12,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168730⟩, True.intro⟩, step168731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115018 : Forces 14 118 13 [1,4,0,10,11,12,8,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151214
  decide +kernel

theorem step115019 : Forces 14 118 13 [1,4,0,10,11,0,8,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115020 : Forces 14 118 13 [1,4,0,10,11,0,8,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68657 : Forces 14 118 12 [1,4,0,10,11,0,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step115016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115017⟩, True.intro⟩, True.intro⟩, step115018⟩, True.intro⟩, step115019⟩, True.intro⟩, step115020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115021 : Forces 14 118 13 [1,4,0,10,0,11,8,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115022 : Forces 14 118 13 [1,4,12,10,0,11,8,0,3,0,6,7,2] [] Required := by
  refine priced 10000 [(588,p 0xd9aa495250712830f1ca40c51852882942),(1177,p 0xb96a49325071a2948),(588,p 0x9420294a)] ?_
  decide +kernel

theorem step168732 : Forces 14 118 15 [1,4,0,10,12,11,8,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168733 : Forces 14 118 15 [1,4,14,10,12,11,8,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step168734 : Forces 14 118 15 [1,4,0,10,12,11,8,14,3,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step168735 : Forces 14 118 15 [1,4,0,10,12,11,8,0,3,14,6,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step151215 : Forces 14 118 14 [1,4,0,10,12,11,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168734⟩, True.intro⟩, step168735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115023 : Forces 14 118 13 [1,4,0,10,12,11,8,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151215
  decide +kernel

theorem step115024 : Forces 14 118 13 [1,4,0,10,0,11,8,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115025 : Forces 14 118 13 [1,4,0,10,0,11,8,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68658 : Forces 14 118 12 [1,4,0,10,0,11,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step115021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115022⟩, True.intro⟩, step115023⟩, True.intro⟩, True.intro⟩, step115024⟩, True.intro⟩, step115025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68659 : Forces 14 118 12 [1,4,0,10,0,0,8,11,3,0,6,7,2] [] Required := by
  refine priced 40 [(2,p 0x1b35491aa40b51c9a639482c518828c2),(1,p 0xd9aa48b52099e31482c418820c2),(1,p 0x1529491e294a24318818c2),(11,p 0x34529418c6)] ?_
  decide +kernel

theorem step68660 : Forces 14 118 12 [1,4,0,10,0,0,8,0,3,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36211 : Forces 14 118 11 [1,4,0,10,0,0,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step68655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68656⟩, True.intro⟩, step68657⟩, step68658⟩, True.intro⟩, step68659⟩, True.intro⟩, step68660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68661 : Forces 14 118 12 [1,4,0,0,10,0,8,0,3,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step68662 : Forces 14 118 12 [1,4,11,0,10,0,8,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115026 : Forces 14 118 13 [1,4,0,11,10,0,8,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115027 : Forces 14 118 13 [1,4,12,11,10,0,8,0,3,0,6,7,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e4c73143988),(769,p 0xb94a49325071e398a),(385,p 0x2a52924c941c398c)] ?_
  decide +kernel

theorem step168736 : Forces 14 118 15 [1,4,0,11,10,12,8,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168737 : Forces 14 118 15 [1,4,14,11,10,12,8,0,3,0,6,7,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step168738 : Forces 14 118 15 [1,4,0,11,10,12,8,14,3,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step168739 : Forces 14 118 15 [1,4,0,11,10,12,8,0,3,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step151216 : Forces 14 118 14 [1,4,0,11,10,12,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168738⟩, True.intro⟩, step168739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115028 : Forces 14 118 13 [1,4,0,11,10,12,8,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151216
  decide +kernel

theorem step115029 : Forces 14 118 13 [1,4,0,11,10,0,8,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115030 : Forces 14 118 13 [1,4,0,11,10,0,8,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68663 : Forces 14 118 12 [1,4,0,11,10,0,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step115026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115027⟩, True.intro⟩, True.intro⟩, step115028⟩, True.intro⟩, step115029⟩, True.intro⟩, step115030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115031 : Forces 14 118 13 [1,4,0,0,10,11,8,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step168740 : Forces 14 118 15 [1,4,12,0,10,11,8,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step168741 : Forces 14 118 15 [1,4,12,14,10,11,8,0,3,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step168742 : Forces 14 118 15 [1,4,12,0,10,11,8,14,3,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step168743 : Forces 14 118 15 [1,4,12,0,10,11,8,0,3,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step151217 : Forces 14 118 14 [1,4,12,0,10,11,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168742⟩, True.intro⟩, step168743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115032 : Forces 14 118 13 [1,4,12,0,10,11,8,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151217
  decide +kernel

theorem step168744 : Forces 14 118 15 [1,4,0,12,10,11,8,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168745 : Forces 14 118 15 [1,4,14,12,10,11,8,0,3,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step168746 : Forces 14 118 15 [1,4,0,12,10,11,8,14,3,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step168747 : Forces 14 118 15 [1,4,0,12,10,11,8,0,3,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step151218 : Forces 14 118 14 [1,4,0,12,10,11,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168746⟩, True.intro⟩, step168747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115033 : Forces 14 118 13 [1,4,0,12,10,11,8,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151218
  decide +kernel

theorem step115034 : Forces 14 118 13 [1,4,0,0,10,11,8,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115035 : Forces 14 118 13 [1,4,0,0,10,11,8,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68664 : Forces 14 118 12 [1,4,0,0,10,11,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step115031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115032⟩, step115033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115034⟩, True.intro⟩, step115035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68665 : Forces 14 118 12 [1,4,0,0,10,0,8,11,3,0,6,7,2] [] Required := by
  refine priced 9997 [(714,p 0x1b35491aa40b51c992628f34518828c2),(357,p 0xc63091c318818c2),(1786,p 0x18c61218c6)] ?_
  decide +kernel

theorem step68666 : Forces 14 118 12 [1,4,0,0,10,0,8,0,3,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36212 : Forces 14 118 11 [1,4,0,0,10,0,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step68661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68662⟩, step68663⟩, True.intro⟩, step68664⟩, True.intro⟩, step68665⟩, True.intro⟩, step68666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68667 : Forces 14 118 12 [1,4,0,0,0,10,8,0,3,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step68668 : Forces 14 118 12 [1,4,11,0,0,10,8,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step115036 : Forces 14 118 13 [1,4,0,11,0,10,8,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115037 : Forces 14 118 13 [1,4,12,11,0,10,8,0,3,0,6,7,2] [] Required := by
  refine priced 10000 [(588,p 0xd9aa495250712830f1ca40c51852882942),(1177,p 0xb96a49325071a2948),(588,p 0x9420294a)] ?_
  decide +kernel

theorem step168748 : Forces 14 118 15 [1,4,0,11,12,10,8,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168749 : Forces 14 118 15 [1,4,14,11,12,10,8,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step168750 : Forces 14 118 15 [1,4,0,11,12,10,8,14,3,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step168751 : Forces 14 118 15 [1,4,0,11,12,10,8,0,3,14,6,7,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step151219 : Forces 14 118 14 [1,4,0,11,12,10,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168750⟩, True.intro⟩, step168751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115038 : Forces 14 118 13 [1,4,0,11,12,10,8,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151219
  decide +kernel

theorem step115039 : Forces 14 118 13 [1,4,0,11,0,10,8,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115040 : Forces 14 118 13 [1,4,0,11,0,10,8,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68669 : Forces 14 118 12 [1,4,0,11,0,10,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step115036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115037⟩, True.intro⟩, step115038⟩, True.intro⟩, True.intro⟩, step115039⟩, True.intro⟩, step115040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115041 : Forces 14 118 13 [1,4,0,0,11,10,8,0,3,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step115042 : Forces 14 118 13 [1,4,12,0,11,10,8,0,3,0,6,7,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524a92838941868a41852082902),(2,p 0x14a5094202108)] ?_
  decide +kernel

theorem step168752 : Forces 14 118 15 [1,4,0,12,11,10,8,0,3,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168753 : Forces 14 118 15 [1,4,14,12,11,10,8,0,3,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step183492 : Forces 14 118 17 [1,4,0,12,11,10,8,14,3,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183493 : Forces 14 118 17 [1,4,16,12,11,10,8,14,3,0,6,7,2] [] Required := by
  refine collision 1 4 5 8 32 ?_
  decide +kernel

theorem step183494 : Forces 14 118 17 [1,4,0,12,11,10,8,14,3,16,6,7,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step177894 : Forces 14 118 16 [1,4,0,12,11,10,8,14,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step183492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168754 : Forces 14 118 15 [1,4,0,12,11,10,8,14,3,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step177894
  decide +kernel

theorem step168755 : Forces 14 118 15 [1,4,0,12,11,10,8,0,3,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step151220 : Forces 14 118 14 [1,4,0,12,11,10,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step168752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168754⟩, True.intro⟩, step168755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115043 : Forces 14 118 13 [1,4,0,12,11,10,8,0,3,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step151220
  decide +kernel

theorem step115044 : Forces 14 118 13 [1,4,0,0,11,10,8,12,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115045 : Forces 14 118 13 [1,4,0,0,11,10,8,0,3,12,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step68670 : Forces 14 118 12 [1,4,0,0,11,10,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step115041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115042⟩, step115043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115044⟩, True.intro⟩, step115045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68671 : Forces 14 118 12 [1,4,0,0,0,10,8,11,3,0,6,7,2] [] Required := by
  refine priced 10004 [(556,p 0xd9aa48b520528e3cd24418820c2),(555,p 0x2a52923491c318818c2),(1111,p 0x2a52922c91c318818c2),(556,p 0x52942c91c318818c2),(4444,p 0x162108)] ?_
  decide +kernel

theorem step68672 : Forces 14 118 12 [1,4,0,0,0,10,8,0,3,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step36213 : Forces 14 118 11 [1,4,0,0,0,10,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step68667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68668⟩, step68669⟩, step68670⟩, True.intro⟩, True.intro⟩, step68671⟩, True.intro⟩, step68672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36214 : Forces 14 118 11 [1,4,0,0,0,0,8,10,3,0,6,7,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step36215 : Forces 14 118 11 [1,4,0,0,0,0,8,0,3,10,6,7,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step19214 : Forces 14 118 10 [1,4,0,0,0,0,8,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step36209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36210⟩, step36211⟩, step36212⟩, step36213⟩, True.intro⟩, step36214⟩, True.intro⟩, step36215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10071 : Forces 14 118 9 [1,4,0,0,0,0,8,0,3,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step19214
  decide +kernel

theorem step10072 : Forces 14 118 9 [1,4,0,0,0,0,0,8,3,0,6,7,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5246a9055344d2c518828c2),(3077,p 0x79a59218c6)] ?_
  decide +kernel

theorem step10073 : Forces 14 118 9 [1,4,0,0,0,0,0,0,3,8,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1755344f34518828c2),(2,p 0x154d13cd24418820c2),(2,p 0x1344f3491c318818c2)] ?_
  decide +kernel

theorem step4283 : Forces 14 118 8 [1,4,0,0,0,0,0,0,3,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49755344f34518828c2),(2,p 0x36d94a4954d13cd24418820c2),(2,p 0xd94a51344f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
