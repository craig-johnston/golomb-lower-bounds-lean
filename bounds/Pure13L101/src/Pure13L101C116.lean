import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23565 : Forces 13 101 9 [1,2,0,0,0,5,0,0,6,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23566 : Forces 13 101 9 [1,2,8,0,0,5,0,0,6,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step52626 : Forces 13 101 10 [1,2,0,8,0,5,0,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52627 : Forces 13 101 10 [1,2,9,8,0,5,0,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103619 : Forces 13 101 11 [1,2,0,8,9,5,0,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103620 : Forces 13 101 11 [1,2,10,8,9,5,0,0,6,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step256856 : Forces 13 101 13 [1,2,0,8,9,5,10,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256857 : Forces 13 101 13 [1,2,12,8,9,5,10,0,6,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step256858 : Forces 13 101 13 [1,2,0,8,9,5,10,12,6,0,7,4] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step350440 : Forces 13 101 14 [1,2,0,8,9,5,10,0,6,12,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350441 : Forces 13 101 14 [1,2,13,8,9,5,10,0,6,12,7,4] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step350442 : Forces 13 101 14 [1,2,0,8,9,5,10,13,6,12,7,4] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step256859 : Forces 13 101 13 [1,2,0,8,9,5,10,0,6,12,7,4] [] Required := by
  refine splitGap ?_ step350440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169284 : Forces 13 101 12 [1,2,0,8,9,5,10,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step256856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256858⟩, True.intro⟩, step256859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103621 : Forces 13 101 11 [1,2,0,8,9,5,10,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169284
  decide +kernel

theorem step103622 : Forces 13 101 11 [1,2,0,8,9,5,0,10,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step103623 : Forces 13 101 11 [1,2,0,8,9,5,0,0,6,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step52628 : Forces 13 101 10 [1,2,0,8,9,5,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103621⟩, step103622⟩, True.intro⟩, step103623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103624 : Forces 13 101 11 [1,2,0,8,0,5,9,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step103625 : Forces 13 101 11 [1,2,10,8,0,5,9,0,6,0,7,4] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x193149264a0e21061e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step256860 : Forces 13 101 13 [1,2,0,8,10,5,9,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256861 : Forces 13 101 13 [1,2,12,8,10,5,9,0,6,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step256862 : Forces 13 101 13 [1,2,0,8,10,5,9,12,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step256863 : Forces 13 101 13 [1,2,0,8,10,5,9,0,6,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step169285 : Forces 13 101 12 [1,2,0,8,10,5,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step256860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256862⟩, True.intro⟩, step256863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103626 : Forces 13 101 11 [1,2,0,8,10,5,9,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169285
  decide +kernel

theorem step103627 : Forces 13 101 11 [1,2,0,8,0,5,9,10,6,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step103628 : Forces 13 101 11 [1,2,0,8,0,5,9,0,6,10,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52629 : Forces 13 101 10 [1,2,0,8,0,5,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103625⟩, True.intro⟩, step103626⟩, True.intro⟩, True.intro⟩, step103627⟩, True.intro⟩, step103628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103629 : Forces 13 101 11 [1,2,0,8,0,5,0,9,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103630 : Forces 13 101 11 [1,2,10,8,0,5,0,9,6,0,7,4] [] Required := by
  refine priced 10000 [(476,p 0xc98a48c520992731118a40c51862883142),(1429,p 0xc94a49120e61a2948),(476,p 0x39ce)] ?_
  decide +kernel

theorem step103631 : Forces 13 101 11 [1,2,0,8,10,5,0,9,6,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step103632 : Forces 13 101 11 [1,2,0,8,0,5,10,9,6,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step103633 : Forces 13 101 11 [1,2,0,8,0,5,0,9,6,10,7,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52630 : Forces 13 101 10 [1,2,0,8,0,5,0,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step103629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103630⟩, True.intro⟩, step103631⟩, True.intro⟩, step103632⟩, True.intro⟩, True.intro⟩, step103633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103634 : Forces 13 101 11 [1,2,0,8,0,5,0,0,6,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103635 : Forces 13 101 11 [1,2,10,8,0,5,0,0,6,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step103636 : Forces 13 101 11 [1,2,0,8,10,5,0,0,6,9,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step103637 : Forces 13 101 11 [1,2,0,8,0,5,10,0,6,9,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step103638 : Forces 13 101 11 [1,2,0,8,0,5,0,10,6,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52631 : Forces 13 101 10 [1,2,0,8,0,5,0,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step103634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103635⟩, True.intro⟩, step103636⟩, True.intro⟩, step103637⟩, step103638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23567 : Forces 13 101 9 [1,2,0,8,0,5,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step52626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52627⟩, True.intro⟩, step52628⟩, True.intro⟩, step52629⟩, step52630⟩, True.intro⟩, step52631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52632 : Forces 13 101 10 [1,2,0,0,8,5,0,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52633 : Forces 13 101 10 [1,2,9,0,8,5,0,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103639 : Forces 13 101 11 [1,2,0,9,8,5,0,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103640 : Forces 13 101 11 [1,2,10,9,8,5,0,0,6,0,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step256864 : Forces 13 101 13 [1,2,0,9,8,5,10,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256865 : Forces 13 101 13 [1,2,12,9,8,5,10,0,6,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step256866 : Forces 13 101 13 [1,2,0,9,8,5,10,12,6,0,7,4] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step256867 : Forces 13 101 13 [1,2,0,9,8,5,10,0,6,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step169286 : Forces 13 101 12 [1,2,0,9,8,5,10,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step256864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256866⟩, True.intro⟩, step256867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103641 : Forces 13 101 11 [1,2,0,9,8,5,10,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169286
  decide +kernel

theorem step103642 : Forces 13 101 11 [1,2,0,9,8,5,0,10,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step103643 : Forces 13 101 11 [1,2,0,9,8,5,0,0,6,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step52634 : Forces 13 101 10 [1,2,0,9,8,5,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103641⟩, step103642⟩, True.intro⟩, step103643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103644 : Forces 13 101 11 [1,2,0,0,8,5,9,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step103645 : Forces 13 101 11 [1,2,10,0,8,5,9,0,6,0,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step256868 : Forces 13 101 13 [1,2,0,10,8,5,9,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256869 : Forces 13 101 13 [1,2,12,10,8,5,9,0,6,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step256870 : Forces 13 101 13 [1,2,0,10,8,5,9,12,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step256871 : Forces 13 101 13 [1,2,0,10,8,5,9,0,6,12,7,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step169287 : Forces 13 101 12 [1,2,0,10,8,5,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step256868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256870⟩, True.intro⟩, step256871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103646 : Forces 13 101 11 [1,2,0,10,8,5,9,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169287
  decide +kernel

theorem step256872 : Forces 13 101 13 [1,2,0,0,8,5,9,10,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256873 : Forces 13 101 13 [1,2,12,0,8,5,9,10,6,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step256874 : Forces 13 101 13 [1,2,0,12,8,5,9,10,6,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step256875 : Forces 13 101 13 [1,2,0,0,8,5,9,10,6,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step169288 : Forces 13 101 12 [1,2,0,0,8,5,9,10,6,0,7,4] [] Required := by
  refine splitGap ?_ step256872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256873⟩, step256874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103647 : Forces 13 101 11 [1,2,0,0,8,5,9,10,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169288
  decide +kernel

theorem step103648 : Forces 13 101 11 [1,2,0,0,8,5,9,0,6,10,7,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step52635 : Forces 13 101 10 [1,2,0,0,8,5,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103645⟩, step103646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103647⟩, True.intro⟩, step103648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103649 : Forces 13 101 11 [1,2,0,0,8,5,0,9,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step103650 : Forces 13 101 11 [1,2,10,0,8,5,0,9,6,0,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step103651 : Forces 13 101 11 [1,2,0,10,8,5,0,9,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step103652 : Forces 13 101 11 [1,2,0,0,8,5,10,9,6,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step256876 : Forces 13 101 13 [1,2,0,0,8,5,0,9,6,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256877 : Forces 13 101 13 [1,2,12,0,8,5,0,9,6,10,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256878 : Forces 13 101 13 [1,2,0,12,8,5,0,9,6,10,7,4] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step256879 : Forces 13 101 13 [1,2,0,0,8,5,12,9,6,10,7,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step169289 : Forces 13 101 12 [1,2,0,0,8,5,0,9,6,10,7,4] [] Required := by
  refine splitGap ?_ step256876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256877⟩, step256878⟩, True.intro⟩, True.intro⟩, step256879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103653 : Forces 13 101 11 [1,2,0,0,8,5,0,9,6,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169289
  decide +kernel

theorem step52636 : Forces 13 101 10 [1,2,0,0,8,5,0,9,6,0,7,4] [] Required := by
  refine splitGap ?_ step103649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103650⟩, step103651⟩, True.intro⟩, True.intro⟩, step103652⟩, True.intro⟩, True.intro⟩, step103653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103654 : Forces 13 101 11 [1,2,0,0,8,5,0,0,6,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step103655 : Forces 13 101 11 [1,2,10,0,8,5,0,0,6,9,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step256880 : Forces 13 101 13 [1,2,0,10,8,5,0,0,6,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step256881 : Forces 13 101 13 [1,2,12,10,8,5,0,0,6,9,7,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step256882 : Forces 13 101 13 [1,2,0,10,8,5,12,0,6,9,7,4] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step256883 : Forces 13 101 13 [1,2,0,10,8,5,0,12,6,9,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169290 : Forces 13 101 12 [1,2,0,10,8,5,0,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step256880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256882⟩, step256883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103656 : Forces 13 101 11 [1,2,0,10,8,5,0,0,6,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169290
  decide +kernel

theorem step103657 : Forces 13 101 11 [1,2,0,0,8,5,10,0,6,9,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step103658 : Forces 13 101 11 [1,2,0,0,8,5,0,10,6,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52637 : Forces 13 101 10 [1,2,0,0,8,5,0,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step103654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103655⟩, step103656⟩, True.intro⟩, True.intro⟩, step103657⟩, step103658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23568 : Forces 13 101 9 [1,2,0,0,8,5,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step52632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52633⟩, step52634⟩, True.intro⟩, True.intro⟩, step52635⟩, step52636⟩, True.intro⟩, step52637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52638 : Forces 13 101 10 [1,2,0,0,0,5,8,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step52639 : Forces 13 101 10 [1,2,9,0,0,5,8,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103659 : Forces 13 101 11 [1,2,0,9,0,5,8,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step103660 : Forces 13 101 11 [1,2,10,9,0,5,8,0,6,0,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step256884 : Forces 13 101 13 [1,2,0,9,10,5,8,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256885 : Forces 13 101 13 [1,2,12,9,10,5,8,0,6,0,7,4] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step256886 : Forces 13 101 13 [1,2,0,9,10,5,8,12,6,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step256887 : Forces 13 101 13 [1,2,0,9,10,5,8,0,6,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step169291 : Forces 13 101 12 [1,2,0,9,10,5,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step256884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256886⟩, True.intro⟩, step256887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103661 : Forces 13 101 11 [1,2,0,9,10,5,8,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169291
  decide +kernel

theorem step103662 : Forces 13 101 11 [1,2,0,9,0,5,8,10,6,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step103663 : Forces 13 101 11 [1,2,0,9,0,5,8,0,6,10,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52640 : Forces 13 101 10 [1,2,0,9,0,5,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103660⟩, True.intro⟩, step103661⟩, True.intro⟩, True.intro⟩, step103662⟩, True.intro⟩, step103663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103664 : Forces 13 101 11 [1,2,0,0,9,5,8,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step103665 : Forces 13 101 11 [1,2,10,0,9,5,8,0,6,0,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step256888 : Forces 13 101 13 [1,2,0,10,9,5,8,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256889 : Forces 13 101 13 [1,2,12,10,9,5,8,0,6,0,7,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step256890 : Forces 13 101 13 [1,2,0,10,9,5,8,12,6,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step256891 : Forces 13 101 13 [1,2,0,10,9,5,8,0,6,12,7,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step169292 : Forces 13 101 12 [1,2,0,10,9,5,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step256888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256890⟩, True.intro⟩, step256891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103666 : Forces 13 101 11 [1,2,0,10,9,5,8,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169292
  decide +kernel

theorem step103667 : Forces 13 101 11 [1,2,0,0,9,5,8,10,6,0,7,4] [] Required := by
  refine priced 9999 [(230,p 0x64c5246290314716a3133c718838c2),(919,p 0x19314914a40d24418820c2),(345,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step103668 : Forces 13 101 11 [1,2,0,0,9,5,8,0,6,10,7,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step52641 : Forces 13 101 10 [1,2,0,0,9,5,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step103664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103665⟩, step103666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103667⟩, True.intro⟩, step103668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52642 : Forces 13 101 10 [1,2,0,0,0,5,8,9,6,0,7,4] [] Required := by
  refine priced 9998 [(80,p 0x19314918a40b51c528c4d33c718838c2),(1205,p 0x64c524529044d24418820c2),(201,p 0x2e52923cd24418820c2),(120,p 0x3491c318818c2)] ?_
  decide +kernel

theorem step52643 : Forces 13 101 10 [1,2,0,0,0,5,8,0,6,9,7,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23569 : Forces 13 101 9 [1,2,0,0,0,5,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step52638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52639⟩, step52640⟩, step52641⟩, True.intro⟩, True.intro⟩, step52642⟩, True.intro⟩, step52643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52644 : Forces 13 101 10 [1,2,0,0,0,5,0,8,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52645 : Forces 13 101 10 [1,2,9,0,0,5,0,8,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103669 : Forces 13 101 11 [1,2,0,9,0,5,0,8,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103670 : Forces 13 101 11 [1,2,10,9,0,5,0,8,6,0,7,4] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520992730f18a40a51852882942),(1,p 0x39ce)] ?_
  decide +kernel

theorem step103671 : Forces 13 101 11 [1,2,0,9,10,5,0,8,6,0,7,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step103672 : Forces 13 101 11 [1,2,0,9,0,5,10,8,6,0,7,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step103673 : Forces 13 101 11 [1,2,0,9,0,5,0,8,6,10,7,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52646 : Forces 13 101 10 [1,2,0,9,0,5,0,8,6,0,7,4] [] Required := by
  refine splitGap ?_ step103669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103670⟩, True.intro⟩, step103671⟩, True.intro⟩, step103672⟩, True.intro⟩, True.intro⟩, step103673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52647 : Forces 13 101 10 [1,2,0,0,9,5,0,8,6,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step52648 : Forces 13 101 10 [1,2,0,0,0,5,9,8,6,0,7,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step52649 : Forces 13 101 10 [1,2,0,0,0,5,0,8,6,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23570 : Forces 13 101 9 [1,2,0,0,0,5,0,8,6,0,7,4] [] Required := by
  refine splitGap ?_ step52644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52645⟩, step52646⟩, step52647⟩, True.intro⟩, step52648⟩, True.intro⟩, True.intro⟩, step52649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23571 : Forces 13 101 9 [1,2,0,0,0,5,0,0,6,8,7,4] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10812 : Forces 13 101 8 [1,2,0,0,0,5,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step23565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23566⟩, step23567⟩, step23568⟩, True.intro⟩, step23569⟩, step23570⟩, True.intro⟩, step23571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10813 : Forces 13 101 8 [1,2,0,0,0,5,0,0,0,6,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10814 : Forces 13 101 8 [1,2,7,0,0,5,0,0,0,6,0,4] [] Required := by
  refine priced 10005 [(455,p 0xc98b51965528e62278c41862083102),(454,p 0xc98b51555120e61a58841842082102),(455,p 0x3262d45534473986922106),(454,p 0xc96b51544f1ce61a2108),(455,p 0xc96b51344f1ce61a2108)] ?_
  decide +kernel

theorem step23572 : Forces 13 101 9 [1,2,0,7,0,5,0,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23573 : Forces 13 101 9 [1,2,8,7,0,5,0,0,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step23574 : Forces 13 101 9 [1,2,0,7,8,5,0,0,0,6,0,4] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8cb2a94730839441c834618830c2),(555,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step52650 : Forces 13 101 10 [1,2,0,7,0,5,8,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52651 : Forces 13 101 10 [1,2,9,7,0,5,8,0,0,6,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step52652 : Forces 13 101 10 [1,2,0,7,9,5,8,0,0,6,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step103674 : Forces 13 101 11 [1,2,0,7,0,5,8,9,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103675 : Forces 13 101 11 [1,2,10,7,0,5,8,9,0,6,0,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step103676 : Forces 13 101 11 [1,2,0,7,10,5,8,9,0,6,0,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step103677 : Forces 13 101 11 [1,2,0,7,0,5,8,9,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step169293 : Forces 13 101 12 [1,2,0,7,0,5,8,9,0,6,10,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step169294 : Forces 13 101 12 [1,2,11,7,0,5,8,9,0,6,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step169295 : Forces 13 101 12 [1,2,0,7,11,5,8,9,0,6,10,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step169296 : Forces 13 101 12 [1,2,0,7,0,5,8,9,11,6,10,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step103678 : Forces 13 101 11 [1,2,0,7,0,5,8,9,0,6,10,4] [] Required := by
  refine splitGap ?_ step169293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169294⟩, True.intro⟩, step169295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52653 : Forces 13 101 10 [1,2,0,7,0,5,8,9,0,6,0,4] [] Required := by
  refine splitGap ?_ step103674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103675⟩, True.intro⟩, step103676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103677⟩, True.intro⟩, step103678⟩, True.intro⟩
  decide +kernel

theorem step52654 : Forces 13 101 10 [1,2,0,7,0,5,8,0,9,6,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52655 : Forces 13 101 10 [1,2,0,7,0,5,8,0,0,6,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23575 : Forces 13 101 9 [1,2,0,7,0,5,8,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step52650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52651⟩, True.intro⟩, step52652⟩, True.intro⟩, True.intro⟩, step52653⟩, step52654⟩, True.intro⟩, step52655⟩, True.intro⟩
  decide +kernel

theorem step52656 : Forces 13 101 10 [1,2,0,7,0,5,0,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52657 : Forces 13 101 10 [1,2,9,7,0,5,0,8,0,6,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step52658 : Forces 13 101 10 [1,2,0,7,9,5,0,8,0,6,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step103679 : Forces 13 101 11 [1,2,0,7,0,5,9,8,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103680 : Forces 13 101 11 [1,2,10,7,0,5,9,8,0,6,0,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step103681 : Forces 13 101 11 [1,2,0,7,10,5,9,8,0,6,0,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step103682 : Forces 13 101 11 [1,2,0,7,0,5,9,8,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step103683 : Forces 13 101 11 [1,2,0,7,0,5,9,8,0,6,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step52659 : Forces 13 101 10 [1,2,0,7,0,5,9,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step103679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103680⟩, True.intro⟩, step103681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103682⟩, True.intro⟩, step103683⟩, True.intro⟩
  decide +kernel

theorem step52660 : Forces 13 101 10 [1,2,0,7,0,5,0,8,9,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step103684 : Forces 13 101 11 [1,2,0,7,0,5,0,8,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103685 : Forces 13 101 11 [1,2,10,7,0,5,0,8,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103686 : Forces 13 101 11 [1,2,0,7,10,5,0,8,0,6,9,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step103687 : Forces 13 101 11 [1,2,0,7,0,5,10,8,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103688 : Forces 13 101 11 [1,2,0,7,0,5,0,8,10,6,9,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52661 : Forces 13 101 10 [1,2,0,7,0,5,0,8,0,6,9,4] [] Required := by
  refine splitGap ?_ step103684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103685⟩, True.intro⟩, step103686⟩, True.intro⟩, step103687⟩, True.intro⟩, step103688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23576 : Forces 13 101 9 [1,2,0,7,0,5,0,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step52656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52657⟩, True.intro⟩, step52658⟩, True.intro⟩, step52659⟩, True.intro⟩, step52660⟩, True.intro⟩, step52661⟩, True.intro⟩
  decide +kernel

theorem step23577 : Forces 13 101 9 [1,2,0,7,0,5,0,0,8,6,0,4] [] Required := by
  refine priced 10003 [(278,p 0x64c5a862d265728e626414834618830c2),(278,p 0x64c5a862d255320e61e394824418820c2),(833,p 0x64c5a862d255120e61e314824418820c2)] ?_
  decide +kernel

theorem step52662 : Forces 13 101 10 [1,2,0,7,0,5,0,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step52663 : Forces 13 101 10 [1,2,9,7,0,5,0,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52664 : Forces 13 101 10 [1,2,0,7,9,5,0,0,0,6,8,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step52665 : Forces 13 101 10 [1,2,0,7,0,5,9,0,0,6,8,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step103689 : Forces 13 101 11 [1,2,0,7,0,5,0,9,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step103690 : Forces 13 101 11 [1,2,10,7,0,5,0,9,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step169297 : Forces 13 101 12 [1,2,0,7,10,5,0,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step169298 : Forces 13 101 12 [1,2,11,7,10,5,0,9,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350443 : Forces 13 101 14 [1,2,0,7,10,5,11,9,0,6,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350444 : Forces 13 101 14 [1,2,13,7,10,5,11,9,0,6,8,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step350445 : Forces 13 101 14 [1,2,0,7,10,5,11,9,13,6,8,4] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step256892 : Forces 13 101 13 [1,2,0,7,10,5,11,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step350443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169299 : Forces 13 101 12 [1,2,0,7,10,5,11,9,0,6,8,4] [] Required := by
  refine advance 10 12 ?_ step256892
  decide +kernel

theorem step169300 : Forces 13 101 12 [1,2,0,7,10,5,0,9,11,6,8,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step103691 : Forces 13 101 11 [1,2,0,7,10,5,0,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step169297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169299⟩, True.intro⟩, step169300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169301 : Forces 13 101 12 [1,2,0,7,0,5,10,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step169302 : Forces 13 101 12 [1,2,11,7,0,5,10,9,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step169303 : Forces 13 101 12 [1,2,0,7,11,5,10,9,0,6,8,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step169304 : Forces 13 101 12 [1,2,0,7,0,5,10,9,11,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step103692 : Forces 13 101 11 [1,2,0,7,0,5,10,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step169301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169302⟩, True.intro⟩, step169303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103693 : Forces 13 101 11 [1,2,0,7,0,5,0,9,10,6,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52666 : Forces 13 101 10 [1,2,0,7,0,5,0,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step103689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103690⟩, True.intro⟩, step103691⟩, True.intro⟩, step103692⟩, True.intro⟩, step103693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52667 : Forces 13 101 10 [1,2,0,7,0,5,0,0,9,6,8,4] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x55120e61e314824418820c2),(555,p 0x44f1ce61a2948)] ?_
  decide +kernel

theorem step23578 : Forces 13 101 9 [1,2,0,7,0,5,0,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step52662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52663⟩, True.intro⟩, step52664⟩, True.intro⟩, step52665⟩, step52666⟩, step52667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10815 : Forces 13 101 8 [1,2,0,7,0,5,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step23572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23573⟩, True.intro⟩, step23574⟩, True.intro⟩, step23575⟩, step23576⟩, step23577⟩, True.intro⟩, step23578⟩, True.intro⟩
  decide +kernel

theorem step23579 : Forces 13 101 9 [1,2,0,0,7,5,0,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step23580 : Forces 13 101 9 [1,2,8,0,7,5,0,0,0,6,0,4] [] Required := by
  refine priced 10003 [(741,p 0x64c5a8cb2a92730839478c41862083102),(370,p 0x3262d45513c73982108),(370,p 0x192d6a2a89e39cc),(371,p 0xc5ac9a239ce),(741,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step23581 : Forces 13 101 9 [1,2,0,8,7,5,0,0,0,6,0,4] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8cb2a94730839441c834618830c2),(555,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step23582 : Forces 13 101 9 [1,2,0,0,7,5,8,0,0,6,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step52668 : Forces 13 101 10 [1,2,0,0,7,5,0,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52669 : Forces 13 101 10 [1,2,9,0,7,5,0,8,0,6,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52670 : Forces 13 101 10 [1,2,0,9,7,5,0,8,0,6,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52671 : Forces 13 101 10 [1,2,0,0,7,5,9,8,0,6,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52672 : Forces 13 101 10 [1,2,0,0,7,5,0,8,9,6,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step103694 : Forces 13 101 11 [1,2,0,0,7,5,0,8,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103695 : Forces 13 101 11 [1,2,10,0,7,5,0,8,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103696 : Forces 13 101 11 [1,2,0,10,7,5,0,8,0,6,9,4] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step103697 : Forces 13 101 11 [1,2,0,0,7,5,10,8,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step169305 : Forces 13 101 12 [1,2,0,0,7,5,0,8,10,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step169306 : Forces 13 101 12 [1,2,11,0,7,5,0,8,10,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step169307 : Forces 13 101 12 [1,2,0,11,7,5,0,8,10,6,9,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169308 : Forces 13 101 12 [1,2,0,0,7,5,11,8,10,6,9,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step103698 : Forces 13 101 11 [1,2,0,0,7,5,0,8,10,6,9,4] [] Required := by
  refine splitGap ?_ step169305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169306⟩, step169307⟩, True.intro⟩, True.intro⟩, step169308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52673 : Forces 13 101 10 [1,2,0,0,7,5,0,8,0,6,9,4] [] Required := by
  refine splitGap ?_ step103694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103695⟩, step103696⟩, True.intro⟩, True.intro⟩, step103697⟩, True.intro⟩, step103698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23583 : Forces 13 101 9 [1,2,0,0,7,5,0,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step52668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52669⟩, step52670⟩, True.intro⟩, True.intro⟩, step52671⟩, True.intro⟩, step52672⟩, True.intro⟩, step52673⟩, True.intro⟩
  decide +kernel

theorem step52674 : Forces 13 101 10 [1,2,0,0,7,5,0,0,8,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52675 : Forces 13 101 10 [1,2,9,0,7,5,0,0,8,6,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52676 : Forces 13 101 10 [1,2,0,9,7,5,0,0,8,6,0,4] [] Required := by
  refine priced 9996 [(333,p 0x3262d4316932b94730939441c834618830c2),(500,p 0x3262d431692ea92730839439c834618830c2),(334,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step52677 : Forces 13 101 10 [1,2,0,0,7,5,9,0,8,6,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step52678 : Forces 13 101 10 [1,2,0,0,7,5,0,9,8,6,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step52679 : Forces 13 101 10 [1,2,0,0,7,5,0,0,8,6,9,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step23584 : Forces 13 101 9 [1,2,0,0,7,5,0,0,8,6,0,4] [] Required := by
  refine splitGap ?_ step52674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52675⟩, step52676⟩, True.intro⟩, True.intro⟩, step52677⟩, step52678⟩, True.intro⟩, True.intro⟩, step52679⟩, True.intro⟩
  decide +kernel

theorem step23585 : Forces 13 101 9 [1,2,0,0,7,5,0,0,0,6,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10816 : Forces 13 101 8 [1,2,0,0,7,5,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step23579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23580⟩, step23581⟩, True.intro⟩, True.intro⟩, step23582⟩, step23583⟩, step23584⟩, True.intro⟩, step23585⟩, True.intro⟩
  decide +kernel

end Pure13L101
