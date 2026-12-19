import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37941 : Forces 14 118 11 [1,6,0,0,4,9,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step71646 : Forces 14 118 12 [1,6,10,0,4,9,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step71647 : Forces 14 118 12 [1,6,10,11,4,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step118440 : Forces 14 118 13 [1,6,10,0,4,9,11,8,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814938949878c41852082902),(2,p 0xdb6a94940949c68841842082102),(2,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step118441 : Forces 14 118 13 [1,6,10,12,4,9,11,8,0,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step118442 : Forces 14 118 13 [1,6,10,0,4,9,11,8,12,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step169864 : Forces 14 118 15 [1,6,10,0,4,9,11,8,0,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169865 : Forces 14 118 15 [1,6,10,14,4,9,11,8,0,12,0,3,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step178719 : Forces 14 118 16 [1,6,10,0,4,9,11,8,14,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178720 : Forces 14 118 16 [1,6,10,15,4,9,11,8,14,12,0,3,2] [] Required := by
  refine collision 0 6 6 10 45 ?_
  decide +kernel

theorem step178721 : Forces 14 118 16 [1,6,10,0,4,9,11,8,14,12,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step169866 : Forces 14 118 15 [1,6,10,0,4,9,11,8,14,12,0,3,2] [] Required := by
  refine splitGap ?_ step178719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169867 : Forces 14 118 15 [1,6,10,0,4,9,11,8,0,12,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step153081 : Forces 14 118 14 [1,6,10,0,4,9,11,8,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step169864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169866⟩, True.intro⟩, step169867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118443 : Forces 14 118 13 [1,6,10,0,4,9,11,8,0,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153081
  decide +kernel

theorem step118444 : Forces 14 118 13 [1,6,10,0,4,9,11,8,0,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71648 : Forces 14 118 12 [1,6,10,0,4,9,11,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step118440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118442⟩, step118443⟩, step118444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118445 : Forces 14 118 13 [1,6,10,0,4,9,0,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step118446 : Forces 14 118 13 [1,6,10,12,4,9,0,8,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step169868 : Forces 14 118 15 [1,6,10,0,4,9,12,8,11,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step169869 : Forces 14 118 15 [1,6,10,14,4,9,12,8,11,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step169870 : Forces 14 118 15 [1,6,10,0,4,9,12,8,11,14,0,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step169871 : Forces 14 118 15 [1,6,10,0,4,9,12,8,11,0,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step153082 : Forces 14 118 14 [1,6,10,0,4,9,12,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step169868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169870⟩, step169871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118447 : Forces 14 118 13 [1,6,10,0,4,9,12,8,11,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153082
  decide +kernel

theorem step169872 : Forces 14 118 15 [1,6,10,0,4,9,0,8,11,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169873 : Forces 14 118 15 [1,6,10,14,4,9,0,8,11,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step169874 : Forces 14 118 15 [1,6,10,0,4,9,14,8,11,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step169875 : Forces 14 118 15 [1,6,10,0,4,9,0,8,11,12,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step153083 : Forces 14 118 14 [1,6,10,0,4,9,0,8,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step169872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169873⟩, True.intro⟩, True.intro⟩, step169874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118448 : Forces 14 118 13 [1,6,10,0,4,9,0,8,11,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153083
  decide +kernel

theorem step118449 : Forces 14 118 13 [1,6,10,0,4,9,0,8,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71649 : Forces 14 118 12 [1,6,10,0,4,9,0,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step118445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118446⟩, True.intro⟩, True.intro⟩, step118447⟩, True.intro⟩, True.intro⟩, step118448⟩, step118449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118450 : Forces 14 118 13 [1,6,10,0,4,9,0,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step118451 : Forces 14 118 13 [1,6,10,12,4,9,0,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step169876 : Forces 14 118 15 [1,6,10,0,4,9,12,8,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169877 : Forces 14 118 15 [1,6,10,14,4,9,12,8,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step169878 : Forces 14 118 15 [1,6,10,0,4,9,12,8,14,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step169879 : Forces 14 118 15 [1,6,10,0,4,9,12,8,0,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step153084 : Forces 14 118 14 [1,6,10,0,4,9,12,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step169876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169878⟩, True.intro⟩, step169879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118452 : Forces 14 118 13 [1,6,10,0,4,9,12,8,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153084
  decide +kernel

theorem step169880 : Forces 14 118 15 [1,6,10,0,4,9,0,8,12,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169881 : Forces 14 118 15 [1,6,10,14,4,9,0,8,12,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step169882 : Forces 14 118 15 [1,6,10,0,4,9,14,8,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step169883 : Forces 14 118 15 [1,6,10,0,4,9,0,8,12,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step153085 : Forces 14 118 14 [1,6,10,0,4,9,0,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step169880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169881⟩, True.intro⟩, True.intro⟩, step169882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118453 : Forces 14 118 13 [1,6,10,0,4,9,0,8,12,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153085
  decide +kernel

theorem step118454 : Forces 14 118 13 [1,6,10,0,4,9,0,8,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71650 : Forces 14 118 12 [1,6,10,0,4,9,0,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118451⟩, True.intro⟩, True.intro⟩, step118452⟩, True.intro⟩, step118453⟩, True.intro⟩, step118454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71651 : Forces 14 118 12 [1,6,10,0,4,9,0,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step37942 : Forces 14 118 11 [1,6,10,0,4,9,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71647⟩, True.intro⟩, True.intro⟩, step71648⟩, True.intro⟩, step71649⟩, step71650⟩, step71651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37943 : Forces 14 118 11 [1,6,0,10,4,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step71652 : Forces 14 118 12 [1,6,0,0,4,9,10,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step71653 : Forces 14 118 12 [1,6,11,0,4,9,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step71654 : Forces 14 118 12 [1,6,0,11,4,9,10,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step71655 : Forces 14 118 12 [1,6,0,0,4,9,10,8,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step118455 : Forces 14 118 13 [1,6,0,0,4,9,10,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118456 : Forces 14 118 13 [1,6,12,0,4,9,10,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step118457 : Forces 14 118 13 [1,6,0,12,4,9,10,8,0,11,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step118458 : Forces 14 118 13 [1,6,0,0,4,9,10,8,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step118459 : Forces 14 118 13 [1,6,0,0,4,9,10,8,0,11,12,3,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step71656 : Forces 14 118 12 [1,6,0,0,4,9,10,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118456⟩, step118457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118458⟩, True.intro⟩, step118459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71657 : Forces 14 118 12 [1,6,0,0,4,9,10,8,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940d1c318818c2),(1,p 0x2a992940b1c318818c2),(1,p 0x1525291618c6),(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step37944 : Forces 14 118 11 [1,6,0,0,4,9,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71653⟩, step71654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71655⟩, step71656⟩, step71657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71658 : Forces 14 118 12 [1,6,0,0,4,9,0,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step71659 : Forces 14 118 12 [1,6,11,0,4,9,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step71660 : Forces 14 118 12 [1,6,0,11,4,9,0,8,10,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step71661 : Forces 14 118 12 [1,6,0,0,4,9,11,8,10,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step71662 : Forces 14 118 12 [1,6,0,0,4,9,0,8,10,11,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step118460 : Forces 14 118 13 [1,6,0,0,4,9,0,8,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step118461 : Forces 14 118 13 [1,6,12,0,4,9,0,8,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step118462 : Forces 14 118 13 [1,6,0,12,4,9,0,8,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118463 : Forces 14 118 13 [1,6,0,0,4,9,12,8,10,0,11,3,2] [] Required := by
  refine priced 10004 [(345,p 0x366a92354814a39134518828c2),(345,p 0x366a92354814a38f34518828c2),(1034,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step118464 : Forces 14 118 13 [1,6,0,0,4,9,0,8,10,12,11,3,2] [] Required := by
  refine priced 9998 [(545,p 0x1524e612728f34518828c2),(364,p 0x1320e610728d2c518828c2),(303,p 0x111ce60e728b1c318818c2),(121,p 0x1073891c318818c2)] ?_
  decide +kernel

theorem step71663 : Forces 14 118 12 [1,6,0,0,4,9,0,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step118460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118461⟩, step118462⟩, True.intro⟩, True.intro⟩, step118463⟩, True.intro⟩, True.intro⟩, step118464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37945 : Forces 14 118 11 [1,6,0,0,4,9,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71659⟩, step71660⟩, True.intro⟩, True.intro⟩, step71661⟩, True.intro⟩, True.intro⟩, step71662⟩, step71663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71664 : Forces 14 118 12 [1,6,0,0,4,9,0,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step118465 : Forces 14 118 13 [1,6,11,0,4,9,0,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step118466 : Forces 14 118 13 [1,6,11,12,4,9,0,8,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step169884 : Forces 14 118 15 [1,6,11,0,4,9,12,8,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169885 : Forces 14 118 15 [1,6,11,14,4,9,12,8,0,10,0,3,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step178722 : Forces 14 118 16 [1,6,11,0,4,9,12,8,14,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178723 : Forces 14 118 16 [1,6,11,15,4,9,12,8,14,10,0,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step178724 : Forces 14 118 16 [1,6,11,0,4,9,12,8,14,10,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169886 : Forces 14 118 15 [1,6,11,0,4,9,12,8,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step178722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169887 : Forces 14 118 15 [1,6,11,0,4,9,12,8,0,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step153086 : Forces 14 118 14 [1,6,11,0,4,9,12,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step169884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169886⟩, True.intro⟩, step169887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118467 : Forces 14 118 13 [1,6,11,0,4,9,12,8,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153086
  decide +kernel

theorem step169888 : Forces 14 118 15 [1,6,11,0,4,9,0,8,12,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169889 : Forces 14 118 15 [1,6,11,14,4,9,0,8,12,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step169890 : Forces 14 118 15 [1,6,11,0,4,9,14,8,12,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step169891 : Forces 14 118 15 [1,6,11,0,4,9,0,8,12,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step153087 : Forces 14 118 14 [1,6,11,0,4,9,0,8,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step169888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169889⟩, True.intro⟩, True.intro⟩, step169890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118468 : Forces 14 118 13 [1,6,11,0,4,9,0,8,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153087
  decide +kernel

theorem step118469 : Forces 14 118 13 [1,6,11,0,4,9,0,8,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71665 : Forces 14 118 12 [1,6,11,0,4,9,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step118465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118466⟩, True.intro⟩, True.intro⟩, step118467⟩, True.intro⟩, step118468⟩, True.intro⟩, step118469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71666 : Forces 14 118 12 [1,6,0,11,4,9,0,8,0,10,0,3,2] [] Required := by
  refine priced 10004 [(541,p 0x366ad46cd4a0a92730939441c834618830c2),(270,p 0x366ad45ca4a0990730839439c82c518828c2),(270,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step118470 : Forces 14 118 13 [1,6,0,0,4,9,11,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118471 : Forces 14 118 13 [1,6,12,0,4,9,11,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step118472 : Forces 14 118 13 [1,6,0,12,4,9,11,8,0,10,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step118473 : Forces 14 118 13 [1,6,0,0,4,9,11,8,12,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118474 : Forces 14 118 13 [1,6,0,0,4,9,11,8,0,10,12,3,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step71667 : Forces 14 118 12 [1,6,0,0,4,9,11,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step118470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118471⟩, step118472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118473⟩, True.intro⟩, step118474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118475 : Forces 14 118 13 [1,6,0,0,4,9,0,8,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step118476 : Forces 14 118 13 [1,6,12,0,4,9,0,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118477 : Forces 14 118 13 [1,6,0,12,4,9,0,8,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step118478 : Forces 14 118 13 [1,6,0,0,4,9,12,8,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step118479 : Forces 14 118 13 [1,6,0,0,4,9,0,8,11,10,12,3,2] [] Required := by
  refine priced 10001 [(248,p 0x1524e612728f34618828c2),(249,p 0x1524e612728f2c518828c2),(404,p 0x1320e610728d2c518828c2),(341,p 0x111ce60e728b1c318818c2),(93,p 0x88e730b1c318818c2),(31,p 0x1073891c318818c2)] ?_
  decide +kernel

theorem step71668 : Forces 14 118 12 [1,6,0,0,4,9,0,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step118475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118476⟩, step118477⟩, True.intro⟩, True.intro⟩, step118478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71669 : Forces 14 118 12 [1,6,0,0,4,9,0,8,0,10,11,3,2] [] Required := by
  refine priced 10002 [(435,p 0xd9a941524e612728f34618830c2),(869,p 0xa9294111ce60e728d24318818c2),(435,p 0xa9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step37946 : Forces 14 118 11 [1,6,0,0,4,9,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71665⟩, step71666⟩, True.intro⟩, True.intro⟩, step71667⟩, True.intro⟩, step71668⟩, True.intro⟩, step71669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37947 : Forces 14 118 11 [1,6,0,0,4,9,0,8,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20414 : Forces 14 118 10 [1,6,0,0,4,9,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37942⟩, step37943⟩, True.intro⟩, True.intro⟩, step37944⟩, True.intro⟩, step37945⟩, step37946⟩, step37947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37948 : Forces 14 118 11 [1,6,0,0,4,0,9,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step37949 : Forces 14 118 11 [1,6,10,0,4,0,9,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step71670 : Forces 14 118 12 [1,6,0,10,4,0,9,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step71671 : Forces 14 118 12 [1,6,11,10,4,0,9,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step71672 : Forces 14 118 12 [1,6,0,10,4,11,9,8,0,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0xdb6b94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step118480 : Forces 14 118 13 [1,6,0,10,4,0,9,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118481 : Forces 14 118 13 [1,6,12,10,4,0,9,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118482 : Forces 14 118 13 [1,6,0,10,4,12,9,8,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step118483 : Forces 14 118 13 [1,6,0,10,4,0,9,8,11,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118484 : Forces 14 118 13 [1,6,0,10,4,0,9,8,11,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71673 : Forces 14 118 12 [1,6,0,10,4,0,9,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step118480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118481⟩, True.intro⟩, True.intro⟩, step118482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118483⟩, step118484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71674 : Forces 14 118 12 [1,6,0,10,4,0,9,8,0,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step71675 : Forces 14 118 12 [1,6,0,10,4,0,9,8,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37950 : Forces 14 118 11 [1,6,0,10,4,0,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71671⟩, True.intro⟩, True.intro⟩, step71672⟩, True.intro⟩, True.intro⟩, step71673⟩, step71674⟩, step71675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71676 : Forces 14 118 12 [1,6,0,0,4,10,9,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step71677 : Forces 14 118 12 [1,6,11,0,4,10,9,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step71678 : Forces 14 118 12 [1,6,0,11,4,10,9,8,0,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0xdb6b94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step71679 : Forces 14 118 12 [1,6,0,0,4,10,9,8,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step118485 : Forces 14 118 13 [1,6,0,0,4,10,9,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118486 : Forces 14 118 13 [1,6,12,0,4,10,9,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step118487 : Forces 14 118 13 [1,6,0,12,4,10,9,8,0,11,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step118488 : Forces 14 118 13 [1,6,0,0,4,10,9,8,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step118489 : Forces 14 118 13 [1,6,0,0,4,10,9,8,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71680 : Forces 14 118 12 [1,6,0,0,4,10,9,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118486⟩, step118487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118488⟩, True.intro⟩, step118489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71681 : Forces 14 118 12 [1,6,0,0,4,10,9,8,0,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step37951 : Forces 14 118 11 [1,6,0,0,4,10,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71677⟩, step71678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71679⟩, step71680⟩, step71681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71682 : Forces 14 118 12 [1,6,0,0,4,0,9,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step71683 : Forces 14 118 12 [1,6,11,0,4,0,9,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step118490 : Forces 14 118 13 [1,6,0,11,4,0,9,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118491 : Forces 14 118 13 [1,6,12,11,4,0,9,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step118492 : Forces 14 118 13 [1,6,0,11,4,12,9,8,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step118493 : Forces 14 118 13 [1,6,0,11,4,0,9,8,10,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118494 : Forces 14 118 13 [1,6,0,11,4,0,9,8,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71684 : Forces 14 118 12 [1,6,0,11,4,0,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step118490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118491⟩, True.intro⟩, True.intro⟩, step118492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118493⟩, step118494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118495 : Forces 14 118 13 [1,6,0,0,4,11,9,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step118496 : Forces 14 118 13 [1,6,12,0,4,11,9,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step118497 : Forces 14 118 13 [1,6,0,12,4,11,9,8,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step118498 : Forces 14 118 13 [1,6,0,0,4,11,9,8,10,12,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x6cd5a86ad2356816b3913c618830c2),(1053,p 0x1ab58b1c318818c2)] ?_
  decide +kernel

theorem step118499 : Forces 14 118 13 [1,6,0,0,4,11,9,8,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71685 : Forces 14 118 12 [1,6,0,0,4,11,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step118495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118496⟩, step118497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118498⟩, step118499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118500 : Forces 14 118 13 [1,6,0,0,4,0,9,8,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step118501 : Forces 14 118 13 [1,6,12,0,4,0,9,8,10,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step118502 : Forces 14 118 13 [1,6,0,12,4,0,9,8,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118503 : Forces 14 118 13 [1,6,0,0,4,12,9,8,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step118504 : Forces 14 118 13 [1,6,0,0,4,0,9,8,10,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71686 : Forces 14 118 12 [1,6,0,0,4,0,9,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step118500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118501⟩, step118502⟩, True.intro⟩, step118503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118505 : Forces 14 118 13 [1,6,0,0,4,0,9,8,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step118506 : Forces 14 118 13 [1,6,12,0,4,0,9,8,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step118507 : Forces 14 118 13 [1,6,0,12,4,0,9,8,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118508 : Forces 14 118 13 [1,6,0,0,4,12,9,8,10,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step118509 : Forces 14 118 13 [1,6,0,0,4,0,9,8,10,12,11,3,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step71687 : Forces 14 118 12 [1,6,0,0,4,0,9,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step118505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118506⟩, step118507⟩, True.intro⟩, step118508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37952 : Forces 14 118 11 [1,6,0,0,4,0,9,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71683⟩, step71684⟩, True.intro⟩, step71685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71686⟩, step71687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71688 : Forces 14 118 12 [1,6,0,0,4,0,9,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step71689 : Forces 14 118 12 [1,6,11,0,4,0,9,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step118510 : Forces 14 118 13 [1,6,0,11,4,0,9,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step118511 : Forces 14 118 13 [1,6,12,11,4,0,9,8,0,10,0,3,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step118512 : Forces 14 118 13 [1,6,0,11,4,12,9,8,0,10,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step118513 : Forces 14 118 13 [1,6,0,11,4,0,9,8,12,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118514 : Forces 14 118 13 [1,6,0,11,4,0,9,8,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71690 : Forces 14 118 12 [1,6,0,11,4,0,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step118510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118511⟩, True.intro⟩, True.intro⟩, step118512⟩, True.intro⟩, True.intro⟩, step118513⟩, True.intro⟩, step118514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118515 : Forces 14 118 13 [1,6,0,0,4,11,9,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step153088 : Forces 14 118 14 [1,6,12,0,4,11,9,8,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153089 : Forces 14 118 14 [1,6,12,13,4,11,9,8,0,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step169892 : Forces 14 118 15 [1,6,12,0,4,11,9,8,13,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169893 : Forces 14 118 15 [1,6,12,14,4,11,9,8,13,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step169894 : Forces 14 118 15 [1,6,12,0,4,11,9,8,13,10,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step153090 : Forces 14 118 14 [1,6,12,0,4,11,9,8,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step169892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153091 : Forces 14 118 14 [1,6,12,0,4,11,9,8,0,10,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step118516 : Forces 14 118 13 [1,6,12,0,4,11,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step153088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153090⟩, True.intro⟩, step153091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118517 : Forces 14 118 13 [1,6,0,12,4,11,9,8,0,10,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step118518 : Forces 14 118 13 [1,6,0,0,4,11,9,8,12,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118519 : Forces 14 118 13 [1,6,0,0,4,11,9,8,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71691 : Forces 14 118 12 [1,6,0,0,4,11,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step118515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118516⟩, step118517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118518⟩, True.intro⟩, step118519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118520 : Forces 14 118 13 [1,6,0,0,4,0,9,8,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step118521 : Forces 14 118 13 [1,6,12,0,4,0,9,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118522 : Forces 14 118 13 [1,6,0,12,4,0,9,8,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118523 : Forces 14 118 13 [1,6,0,0,4,12,9,8,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step118524 : Forces 14 118 13 [1,6,0,0,4,0,9,8,11,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71692 : Forces 14 118 12 [1,6,0,0,4,0,9,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step118520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118521⟩, step118522⟩, True.intro⟩, step118523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118525 : Forces 14 118 13 [1,6,0,0,4,0,9,8,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step118526 : Forces 14 118 13 [1,6,12,0,4,0,9,8,0,10,11,3,2] [] Required := by
  refine priced 10001 [(154,p 0x6cc4a0524e44831468a41852082902),(615,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step118527 : Forces 14 118 13 [1,6,0,12,4,0,9,8,0,10,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118528 : Forces 14 118 13 [1,6,0,0,4,12,9,8,0,10,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step118529 : Forces 14 118 13 [1,6,0,0,4,0,9,8,12,10,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step71693 : Forces 14 118 12 [1,6,0,0,4,0,9,8,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step118525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118526⟩, step118527⟩, True.intro⟩, step118528⟩, True.intro⟩, True.intro⟩, step118529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37953 : Forces 14 118 11 [1,6,0,0,4,0,9,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71689⟩, step71690⟩, True.intro⟩, step71691⟩, True.intro⟩, True.intro⟩, step71692⟩, True.intro⟩, step71693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71694 : Forces 14 118 12 [1,6,0,0,4,0,9,8,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step71695 : Forces 14 118 12 [1,6,11,0,4,0,9,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step71696 : Forces 14 118 12 [1,6,0,11,4,0,9,8,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step71697 : Forces 14 118 12 [1,6,0,0,4,11,9,8,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step118530 : Forces 14 118 13 [1,6,0,0,4,0,9,8,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step118531 : Forces 14 118 13 [1,6,12,0,4,0,9,8,11,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118532 : Forces 14 118 13 [1,6,0,12,4,0,9,8,11,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step118533 : Forces 14 118 13 [1,6,0,0,4,12,9,8,11,0,10,3,2] [] Required := by
  refine priced 10000 [(625,p 0x366a92354814a39134518828c2),(156,p 0xd94a48b1c318818c2),(1094,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step118534 : Forces 14 118 13 [1,6,0,0,4,0,9,8,11,12,10,3,2] [] Required := by
  refine priced 10002 [(667,p 0x990628f2c518828c2),(666,p 0x78c628b1c318818c2),(2000,p 0x18c61218c6)] ?_
  decide +kernel

theorem step71698 : Forces 14 118 12 [1,6,0,0,4,0,9,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step118530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118531⟩, step118532⟩, True.intro⟩, step118533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118535 : Forces 14 118 13 [1,6,0,0,4,0,9,8,0,11,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step118536 : Forces 14 118 13 [1,6,12,0,4,0,9,8,0,11,10,3,2] [] Required := by
  refine priced 10001 [(154,p 0x6cc4a0524e44831468a41852082902),(615,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step169895 : Forces 14 118 15 [1,6,0,12,4,0,9,8,0,11,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169896 : Forces 14 118 15 [1,6,14,12,4,0,9,8,0,11,10,3,2] [] Required := by
  refine collision 2 4 9 13 26 ?_
  decide +kernel

theorem step169897 : Forces 14 118 15 [1,6,0,12,4,14,9,8,0,11,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step169898 : Forces 14 118 15 [1,6,0,12,4,0,9,8,14,11,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step153092 : Forces 14 118 14 [1,6,0,12,4,0,9,8,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step169895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169896⟩, True.intro⟩, True.intro⟩, step169897⟩, True.intro⟩, True.intro⟩, step169898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118537 : Forces 14 118 13 [1,6,0,12,4,0,9,8,0,11,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153092
  decide +kernel

theorem step118538 : Forces 14 118 13 [1,6,0,0,4,12,9,8,0,11,10,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step118539 : Forces 14 118 13 [1,6,0,0,4,0,9,8,12,11,10,3,2] [] Required := by
  refine priced 10002 [(667,p 0x990628f2c518828c2),(666,p 0x78c628b1c318818c2),(2000,p 0x18c61218c6)] ?_
  decide +kernel

theorem step71699 : Forces 14 118 12 [1,6,0,0,4,0,9,8,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step118535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118536⟩, step118537⟩, True.intro⟩, step118538⟩, True.intro⟩, True.intro⟩, step118539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37954 : Forces 14 118 11 [1,6,0,0,4,0,9,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step71694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71695⟩, step71696⟩, True.intro⟩, step71697⟩, True.intro⟩, True.intro⟩, step71698⟩, step71699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20415 : Forces 14 118 10 [1,6,0,0,4,0,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37949⟩, step37950⟩, True.intro⟩, step37951⟩, True.intro⟩, True.intro⟩, step37952⟩, step37953⟩, step37954⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
