import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28145 : Forces 14 118 11 [1,3,0,0,7,5,9,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step28146 : Forces 14 118 11 [1,3,10,0,7,5,9,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step28147 : Forces 14 118 11 [1,3,0,10,7,5,9,0,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6db6d52907128308414420834518828c2)] ?_
  decide +kernel

theorem step28148 : Forces 14 118 11 [1,3,0,0,7,5,9,10,0,0,0,6,2] [] Required := by
  refine priced 9999 [(345,p 0x6db6cb4a0524e292612929134618830c2),(172,p 0x6db6ca4a0524e252612929134618830c2),(173,p 0xdb2a92940d24318818c2),(1034,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step51843 : Forces 14 118 12 [1,3,0,0,7,5,9,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step51844 : Forces 14 118 12 [1,3,11,0,7,5,9,0,10,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step51845 : Forces 14 118 12 [1,3,0,11,7,5,9,0,10,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step51846 : Forces 14 118 12 [1,3,0,0,7,5,9,11,10,0,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step51847 : Forces 14 118 12 [1,3,0,0,7,5,9,0,10,11,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step51848 : Forces 14 118 12 [1,3,0,0,7,5,9,0,10,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0x5ca524990838d1c318818c2)] ?_
  decide +kernel

theorem step28149 : Forces 14 118 11 [1,3,0,0,7,5,9,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step51843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51844⟩, step51845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51846⟩, True.intro⟩, step51847⟩, step51848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51849 : Forces 14 118 12 [1,3,0,0,7,5,9,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step51850 : Forces 14 118 12 [1,3,11,0,7,5,9,0,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step51851 : Forces 14 118 12 [1,3,0,11,7,5,9,0,0,10,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46d72907148308414420834618830c2),(769,p 0x1b356a32a928388418420a2c418820c2)] ?_
  decide +kernel

theorem step51852 : Forces 14 118 12 [1,3,0,0,7,5,9,11,0,10,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x366ad46cb4a0524e252612929134618830c2),(1111,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step51853 : Forces 14 118 12 [1,3,0,0,7,5,9,0,11,10,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step51854 : Forces 14 118 12 [1,3,0,0,7,5,9,0,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step28150 : Forces 14 118 11 [1,3,0,0,7,5,9,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step51849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51850⟩, step51851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51852⟩, step51853⟩, True.intro⟩, step51854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28151 : Forces 14 118 11 [1,3,0,0,7,5,9,0,0,0,10,6,2] [] Required := by
  refine priced 9998 [(333,p 0x36dae520e250612829134618830c2),(500,p 0x1b553210710830d1c318818c2),(834,p 0x17553210710830d1c318818c2),(666,p 0x2e990840b1c318818c2)] ?_
  decide +kernel

theorem step14923 : Forces 14 118 10 [1,3,0,0,7,5,9,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28146⟩, step28147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28148⟩, step28149⟩, step28150⟩, step28151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28152 : Forces 14 118 11 [1,3,0,0,7,5,0,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step28153 : Forces 14 118 11 [1,3,10,0,7,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6db54a4a0990730839468a41852082902),(1,p 0xbaa992940739c2108),(2,p 0x175494a439ce),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step28154 : Forces 14 118 11 [1,3,0,10,7,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 87 [(1,p 0x6db6cc4a0a92730939441c834618830c2),(2,p 0x6db6cc4a0a92730839441c834618830c2),(1,p 0x6db6cb4a0a92730839441c834618830c2),(3,p 0x6db6cb4a0a92730839441c834518828c2),(1,p 0x6db5ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step28155 : Forces 14 118 11 [1,3,0,0,7,5,10,9,0,0,0,6,2] [] Required := by
  refine priced 9999 [(345,p 0x6db6cb4a0524e292612929134618830c2),(172,p 0x6db6ca4a0524e252612929134618830c2),(173,p 0xdb2a92940d24318818c2),(1034,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step51855 : Forces 14 118 12 [1,3,0,0,7,5,0,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step51856 : Forces 14 118 12 [1,3,11,0,7,5,0,9,10,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa48b520992730939478c41862083102),(2308,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step51857 : Forces 14 118 12 [1,3,0,11,7,5,0,9,10,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step51858 : Forces 14 118 12 [1,3,0,0,7,5,11,9,10,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step51859 : Forces 14 118 12 [1,3,0,0,7,5,0,9,10,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51860 : Forces 14 118 12 [1,3,0,0,7,5,0,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step28156 : Forces 14 118 11 [1,3,0,0,7,5,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step51855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51856⟩, step51857⟩, True.intro⟩, True.intro⟩, step51858⟩, True.intro⟩, True.intro⟩, step51859⟩, step51860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51861 : Forces 14 118 12 [1,3,0,0,7,5,0,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51862 : Forces 14 118 12 [1,3,11,0,7,5,0,9,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step51863 : Forces 14 118 12 [1,3,0,11,7,5,0,9,0,10,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step134894 : Forces 14 118 14 [1,3,0,0,7,5,11,9,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step134895 : Forces 14 118 14 [1,3,13,0,7,5,11,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step134896 : Forces 14 118 14 [1,3,0,13,7,5,11,9,0,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step134897 : Forces 14 118 14 [1,3,0,0,7,5,11,9,13,10,0,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step134898 : Forces 14 118 14 [1,3,0,0,7,5,11,9,0,10,13,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step90914 : Forces 14 118 13 [1,3,0,0,7,5,11,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step134894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134895⟩, step134896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134897⟩, True.intro⟩, step134898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51864 : Forces 14 118 12 [1,3,0,0,7,5,11,9,0,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step90914
  decide +kernel

theorem step51865 : Forces 14 118 12 [1,3,0,0,7,5,0,9,11,10,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step134899 : Forces 14 118 14 [1,3,0,0,7,5,0,9,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134900 : Forces 14 118 14 [1,3,13,0,7,5,0,9,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step161757 : Forces 14 118 15 [1,3,0,13,7,5,0,9,0,10,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step161758 : Forces 14 118 15 [1,3,14,13,7,5,0,9,0,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161759 : Forces 14 118 15 [1,3,0,13,7,5,14,9,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step161760 : Forces 14 118 15 [1,3,0,13,7,5,0,9,14,10,11,6,2] [] Required := by
  refine priced 9997 [(625,p 0xa94730939441c834618830c2),(208,p 0x992730839439c834618830c2)] ?_
  decide +kernel

theorem step134901 : Forces 14 118 14 [1,3,0,13,7,5,0,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step161757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161759⟩, True.intro⟩, step161760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134902 : Forces 14 118 14 [1,3,0,0,7,5,13,9,0,10,11,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step161761 : Forces 14 118 15 [1,3,0,0,7,5,0,9,13,10,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161762 : Forces 14 118 15 [1,3,14,0,7,5,0,9,13,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161763 : Forces 14 118 15 [1,3,0,14,7,5,0,9,13,10,11,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step161764 : Forces 14 118 15 [1,3,0,0,7,5,14,9,13,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step134903 : Forces 14 118 14 [1,3,0,0,7,5,0,9,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step161761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161762⟩, step161763⟩, True.intro⟩, True.intro⟩, step161764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90915 : Forces 14 118 13 [1,3,0,0,7,5,0,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step134899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134900⟩, step134901⟩, True.intro⟩, True.intro⟩, step134902⟩, True.intro⟩, step134903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51866 : Forces 14 118 12 [1,3,0,0,7,5,0,9,0,10,11,6,2] [] Required := by
  refine advance 4 6 ?_ step90915
  decide +kernel

theorem step28157 : Forces 14 118 11 [1,3,0,0,7,5,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step51861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51862⟩, step51863⟩, True.intro⟩, True.intro⟩, step51864⟩, True.intro⟩, step51865⟩, True.intro⟩, step51866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51867 : Forces 14 118 12 [1,3,0,0,7,5,0,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51868 : Forces 14 118 12 [1,3,11,0,7,5,0,9,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step51869 : Forces 14 118 12 [1,3,0,11,7,5,0,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step51870 : Forces 14 118 12 [1,3,0,0,7,5,11,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step134904 : Forces 14 118 14 [1,3,0,0,7,5,0,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134905 : Forces 14 118 14 [1,3,13,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134906 : Forces 14 118 14 [1,3,0,13,7,5,0,9,11,0,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step134907 : Forces 14 118 14 [1,3,0,0,7,5,13,9,11,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step161765 : Forces 14 118 15 [1,3,0,0,7,5,0,9,11,13,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161766 : Forces 14 118 15 [1,3,14,0,7,5,0,9,11,13,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step161767 : Forces 14 118 15 [1,3,0,14,7,5,0,9,11,13,10,6,2] [] Required := by
  refine priced 9997 [(625,p 0xa94730939441c834618830c2),(208,p 0x992730839439c834618830c2)] ?_
  decide +kernel

theorem step161768 : Forces 14 118 15 [1,3,0,0,7,5,14,9,11,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step134908 : Forces 14 118 14 [1,3,0,0,7,5,0,9,11,13,10,6,2] [] Required := by
  refine splitGap ?_ step161765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161766⟩, step161767⟩, True.intro⟩, True.intro⟩, step161768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90916 : Forces 14 118 13 [1,3,0,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step134904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134905⟩, step134906⟩, True.intro⟩, True.intro⟩, step134907⟩, True.intro⟩, True.intro⟩, step134908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51871 : Forces 14 118 12 [1,3,0,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step90916
  decide +kernel

theorem step134909 : Forces 14 118 14 [1,3,0,0,7,5,0,9,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134910 : Forces 14 118 14 [1,3,13,0,7,5,0,9,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134911 : Forces 14 118 14 [1,3,0,13,7,5,0,9,0,11,10,6,2] [] Required := by
  refine priced 10001 [(463,p 0x6cd4a0a92730939441c834618830c2),(185,p 0x6cb4a0992730839439c834618830c2),(556,p 0x2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step134912 : Forces 14 118 14 [1,3,0,0,7,5,13,9,0,11,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step161769 : Forces 14 118 15 [1,3,0,0,7,5,0,9,13,11,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161770 : Forces 14 118 15 [1,3,14,0,7,5,0,9,13,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step161771 : Forces 14 118 15 [1,3,0,14,7,5,0,9,13,11,10,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step161772 : Forces 14 118 15 [1,3,0,0,7,5,14,9,13,11,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step134913 : Forces 14 118 14 [1,3,0,0,7,5,0,9,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step161769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161770⟩, step161771⟩, True.intro⟩, True.intro⟩, step161772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90917 : Forces 14 118 13 [1,3,0,0,7,5,0,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step134909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134910⟩, step134911⟩, True.intro⟩, True.intro⟩, step134912⟩, True.intro⟩, step134913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51872 : Forces 14 118 12 [1,3,0,0,7,5,0,9,0,11,10,6,2] [] Required := by
  refine advance 4 6 ?_ step90917
  decide +kernel

theorem step28158 : Forces 14 118 11 [1,3,0,0,7,5,0,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step51867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51868⟩, step51869⟩, True.intro⟩, True.intro⟩, step51870⟩, True.intro⟩, step51871⟩, step51872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14924 : Forces 14 118 10 [1,3,0,0,7,5,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28153⟩, step28154⟩, True.intro⟩, True.intro⟩, step28155⟩, True.intro⟩, step28156⟩, step28157⟩, step28158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28159 : Forces 14 118 11 [1,3,0,0,7,5,0,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step28160 : Forces 14 118 11 [1,3,10,0,7,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6db35492ea92730939478c41862083102),(769,p 0x19294a2239ce),(770,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step28161 : Forces 14 118 11 [1,3,0,10,7,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x6db35492ea92730939441c834618830c2),(312,p 0x6db35492ea92730839439c834518828c2),(313,p 0x6db35492e992730839439c834518828c2),(312,p 0xb5ac4210)] ?_
  decide +kernel

theorem step51873 : Forces 14 118 12 [1,3,0,0,7,5,10,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step51874 : Forces 14 118 12 [1,3,11,0,7,5,10,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step51875 : Forces 14 118 12 [1,3,0,11,7,5,10,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step51876 : Forces 14 118 12 [1,3,0,0,7,5,10,11,9,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step134914 : Forces 14 118 14 [1,3,0,0,7,5,10,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134915 : Forces 14 118 14 [1,3,13,0,7,5,10,0,9,11,0,6,2] [] Required := by
  refine priced 9999 [(312,p 0x1b356a1ab497290714830941478c41862083102),(313,p 0x1b356a1ab497290712830941478c41862083102),(937,p 0x365ad44c841c2908)] ?_
  decide +kernel

theorem step134916 : Forces 14 118 14 [1,3,0,13,7,5,10,0,9,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step134917 : Forces 14 118 14 [1,3,0,0,7,5,10,13,9,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step161773 : Forces 14 118 15 [1,3,0,0,7,5,10,0,9,11,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step161774 : Forces 14 118 15 [1,3,14,0,7,5,10,0,9,11,13,6,2] [] Required := by
  refine priced 5 [(1,p 0x4c841c2908),(1,p 0x84202908),(1,p 0x84202108)] ?_
  decide +kernel

theorem step161775 : Forces 14 118 15 [1,3,0,14,7,5,10,0,9,11,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step161776 : Forces 14 118 15 [1,3,0,0,7,5,10,14,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step134918 : Forces 14 118 14 [1,3,0,0,7,5,10,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step161773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161774⟩, step161775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90918 : Forces 14 118 13 [1,3,0,0,7,5,10,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step134914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134915⟩, step134916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134917⟩, True.intro⟩, True.intro⟩, step134918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51877 : Forces 14 118 12 [1,3,0,0,7,5,10,0,9,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step90918
  decide +kernel

theorem step51878 : Forces 14 118 12 [1,3,0,0,7,5,10,0,9,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0x5ca524990838d1c318818c2)] ?_
  decide +kernel

theorem step28162 : Forces 14 118 11 [1,3,0,0,7,5,10,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step51873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51874⟩, step51875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51876⟩, True.intro⟩, step51877⟩, step51878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51879 : Forces 14 118 12 [1,3,0,0,7,5,0,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step51880 : Forces 14 118 12 [1,3,11,0,7,5,0,10,9,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa48b520992730939478c41862083102),(2308,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step51881 : Forces 14 118 12 [1,3,0,11,7,5,0,10,9,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step51882 : Forces 14 118 12 [1,3,0,0,7,5,11,10,9,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step51883 : Forces 14 118 12 [1,3,0,0,7,5,0,10,9,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51884 : Forces 14 118 12 [1,3,0,0,7,5,0,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step28163 : Forces 14 118 11 [1,3,0,0,7,5,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step51879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51880⟩, step51881⟩, True.intro⟩, True.intro⟩, step51882⟩, True.intro⟩, True.intro⟩, step51883⟩, step51884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51885 : Forces 14 118 12 [1,3,0,0,7,5,0,0,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step51886 : Forces 14 118 12 [1,3,11,0,7,5,0,0,9,10,0,6,2] [] Required := by
  refine priced 9998 [(571,p 0x366ad435692ea92730939478c41862083102),(286,p 0x366ad435692a990730839468a41852082902),(1714,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step51887 : Forces 14 118 12 [1,3,0,11,7,5,0,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step134919 : Forces 14 118 14 [1,3,0,0,7,5,11,0,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134920 : Forces 14 118 14 [1,3,13,0,7,5,11,0,9,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step134921 : Forces 14 118 14 [1,3,0,13,7,5,11,0,9,10,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0x1b356a1ab4972907148309414420834618830c2),(166,p 0xd9ab50d5a4a928389418420a34618830c2)] ?_
  decide +kernel

theorem step134922 : Forces 14 118 14 [1,3,0,0,7,5,11,13,9,10,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad4356918b40f34618830c2),(666,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step134923 : Forces 14 118 14 [1,3,0,0,7,5,11,0,9,10,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step90919 : Forces 14 118 13 [1,3,0,0,7,5,11,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step134919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134920⟩, step134921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134922⟩, True.intro⟩, True.intro⟩, step134923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51888 : Forces 14 118 12 [1,3,0,0,7,5,11,0,9,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step90919
  decide +kernel

theorem step51889 : Forces 14 118 12 [1,3,0,0,7,5,0,11,9,10,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51890 : Forces 14 118 12 [1,3,0,0,7,5,0,0,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28164 : Forces 14 118 11 [1,3,0,0,7,5,0,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step51885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51886⟩, step51887⟩, True.intro⟩, True.intro⟩, step51888⟩, step51889⟩, True.intro⟩, True.intro⟩, step51890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51891 : Forces 14 118 12 [1,3,0,0,7,5,0,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step51892 : Forces 14 118 12 [1,3,11,0,7,5,0,0,9,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step51893 : Forces 14 118 12 [1,3,0,11,7,5,0,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step51894 : Forces 14 118 12 [1,3,0,0,7,5,11,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step134924 : Forces 14 118 14 [1,3,0,0,7,5,0,11,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134925 : Forces 14 118 14 [1,3,13,0,7,5,0,11,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134926 : Forces 14 118 14 [1,3,0,13,7,5,0,11,9,0,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step134927 : Forces 14 118 14 [1,3,0,0,7,5,13,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step161777 : Forces 14 118 15 [1,3,0,0,7,5,0,11,9,13,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161778 : Forces 14 118 15 [1,3,14,0,7,5,0,11,9,13,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step161779 : Forces 14 118 15 [1,3,0,14,7,5,0,11,9,13,10,6,2] [] Required := by
  refine priced 9997 [(625,p 0xa94730939441c834618830c2),(208,p 0x992730839439c834618830c2)] ?_
  decide +kernel

theorem step174143 : Forces 14 118 16 [1,3,0,0,7,5,14,11,9,13,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xf34518828c2),(2,p 0xd24418820c2),(2,p 0x91c318818c2)] ?_
  decide +kernel

theorem step174144 : Forces 14 118 16 [1,3,15,0,7,5,14,11,9,13,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174145 : Forces 14 118 16 [1,3,0,15,7,5,14,11,9,13,10,6,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step161780 : Forces 14 118 15 [1,3,0,0,7,5,14,11,9,13,10,6,2] [] Required := by
  refine splitGap ?_ step174143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174144⟩, step174145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134928 : Forces 14 118 14 [1,3,0,0,7,5,0,11,9,13,10,6,2] [] Required := by
  refine splitGap ?_ step161777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161778⟩, step161779⟩, True.intro⟩, True.intro⟩, step161780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90920 : Forces 14 118 13 [1,3,0,0,7,5,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step134924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134925⟩, step134926⟩, True.intro⟩, True.intro⟩, step134927⟩, True.intro⟩, True.intro⟩, step134928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51895 : Forces 14 118 12 [1,3,0,0,7,5,0,11,9,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step90920
  decide +kernel

theorem step51896 : Forces 14 118 12 [1,3,0,0,7,5,0,0,9,11,10,6,2] [] Required := by
  refine priced 10000 [(476,p 0x6d524e612728f34618830c2),(953,p 0x4d11ce60e728d1c318818c2),(476,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step28165 : Forces 14 118 11 [1,3,0,0,7,5,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step51891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51892⟩, step51893⟩, True.intro⟩, True.intro⟩, step51894⟩, step51895⟩, True.intro⟩, step51896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14925 : Forces 14 118 10 [1,3,0,0,7,5,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step28159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28160⟩, step28161⟩, True.intro⟩, True.intro⟩, step28162⟩, step28163⟩, True.intro⟩, step28164⟩, step28165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28166 : Forces 14 118 11 [1,3,0,0,7,5,0,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step28167 : Forces 14 118 11 [1,3,10,0,7,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 9998 [(256,p 0x6cd5a8daaa92730939478c41862083102),(513,p 0x6cd5a8daa990730839478c41862083102),(3077,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step28168 : Forces 14 118 11 [1,3,0,10,7,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8daea92730839441c834618830c2),(454,p 0x6cd5a8daea92730839439c834518828c2),(455,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step51897 : Forces 14 118 12 [1,3,0,0,7,5,10,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step51898 : Forces 14 118 12 [1,3,11,0,7,5,10,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step51899 : Forces 14 118 12 [1,3,0,11,7,5,10,0,0,9,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46d72907148308414420834618830c2),(769,p 0x1b356a32a928388418420a2c418820c2)] ?_
  decide +kernel

theorem step134929 : Forces 14 118 14 [1,3,0,0,7,5,10,11,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step134930 : Forces 14 118 14 [1,3,13,0,7,5,10,11,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step134931 : Forces 14 118 14 [1,3,0,13,7,5,10,11,0,9,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0xd9ab51b2d2814938a4984a4a34618830c2),(166,p 0x6cd5a8b94940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step134932 : Forces 14 118 14 [1,3,0,0,7,5,10,11,13,9,0,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step134933 : Forces 14 118 14 [1,3,0,0,7,5,10,11,0,9,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step90921 : Forces 14 118 13 [1,3,0,0,7,5,10,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step134929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134930⟩, step134931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134932⟩, True.intro⟩, step134933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51900 : Forces 14 118 12 [1,3,0,0,7,5,10,11,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step90921
  decide +kernel

theorem step134934 : Forces 14 118 14 [1,3,0,0,7,5,10,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134935 : Forces 14 118 14 [1,3,13,0,7,5,10,0,11,9,0,6,2] [] Required := by
  refine priced 10004 [(732,p 0x1b356a1ab497290714830941478c41862083102),(488,p 0xd96b5084202108),(731,p 0xb5ac4210)] ?_
  decide +kernel

theorem step134936 : Forces 14 118 14 [1,3,0,13,7,5,10,0,11,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step161781 : Forces 14 118 15 [1,3,0,0,7,5,10,13,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step161782 : Forces 14 118 15 [1,3,14,0,7,5,10,13,11,9,0,6,2] [] Required := by
  refine priced 9999 [(625,p 0x1b356a1ab48b5a078c41862083102),(937,p 0x6cb5a82908)] ?_
  decide +kernel

theorem step161783 : Forces 14 118 15 [1,3,0,14,7,5,10,13,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step161784 : Forces 14 118 15 [1,3,0,0,7,5,10,13,11,9,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step134937 : Forces 14 118 14 [1,3,0,0,7,5,10,13,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step161781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161782⟩, step161783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134938 : Forces 14 118 14 [1,3,0,0,7,5,10,0,11,9,13,6,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step90922 : Forces 14 118 13 [1,3,0,0,7,5,10,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step134934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134935⟩, step134936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134937⟩, True.intro⟩, True.intro⟩, step134938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51901 : Forces 14 118 12 [1,3,0,0,7,5,10,0,11,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step90922
  decide +kernel

theorem step51902 : Forces 14 118 12 [1,3,0,0,7,5,10,0,0,9,11,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x553210710830d1c318818c2),(1666,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step28169 : Forces 14 118 11 [1,3,0,0,7,5,10,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step51897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51898⟩, step51899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51900⟩, step51901⟩, True.intro⟩, step51902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51903 : Forces 14 118 12 [1,3,0,0,7,5,0,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51904 : Forces 14 118 12 [1,3,11,0,7,5,0,10,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step51905 : Forces 14 118 12 [1,3,0,11,7,5,0,10,0,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step134939 : Forces 14 118 14 [1,3,0,0,7,5,11,10,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step134940 : Forces 14 118 14 [1,3,13,0,7,5,11,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step134941 : Forces 14 118 14 [1,3,0,13,7,5,11,10,0,9,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0xd9ab51b2d2814938a4984a4a34618830c2),(166,p 0x6cd5a8b94940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step134942 : Forces 14 118 14 [1,3,0,0,7,5,11,10,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step134943 : Forces 14 118 14 [1,3,0,0,7,5,11,10,0,9,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step90923 : Forces 14 118 13 [1,3,0,0,7,5,11,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step134939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134940⟩, step134941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134942⟩, True.intro⟩, step134943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51906 : Forces 14 118 12 [1,3,0,0,7,5,11,10,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step90923
  decide +kernel

theorem step51907 : Forces 14 118 12 [1,3,0,0,7,5,0,10,11,9,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step134944 : Forces 14 118 14 [1,3,0,0,7,5,0,10,0,9,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134945 : Forces 14 118 14 [1,3,13,0,7,5,0,10,0,9,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step134946 : Forces 14 118 14 [1,3,0,13,7,5,0,10,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step134947 : Forces 14 118 14 [1,3,0,0,7,5,13,10,0,9,11,6,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step161785 : Forces 14 118 15 [1,3,0,0,7,5,0,10,13,9,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161786 : Forces 14 118 15 [1,3,14,0,7,5,0,10,13,9,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161787 : Forces 14 118 15 [1,3,0,14,7,5,0,10,13,9,11,6,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step161788 : Forces 14 118 15 [1,3,0,0,7,5,14,10,13,9,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step134948 : Forces 14 118 14 [1,3,0,0,7,5,0,10,13,9,11,6,2] [] Required := by
  refine splitGap ?_ step161785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161786⟩, step161787⟩, True.intro⟩, True.intro⟩, step161788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90924 : Forces 14 118 13 [1,3,0,0,7,5,0,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step134944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134945⟩, step134946⟩, True.intro⟩, True.intro⟩, step134947⟩, True.intro⟩, step134948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51908 : Forces 14 118 12 [1,3,0,0,7,5,0,10,0,9,11,6,2] [] Required := by
  refine advance 4 6 ?_ step90924
  decide +kernel

theorem step28170 : Forces 14 118 11 [1,3,0,0,7,5,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step51903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51904⟩, step51905⟩, True.intro⟩, True.intro⟩, step51906⟩, True.intro⟩, step51907⟩, True.intro⟩, step51908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51909 : Forces 14 118 12 [1,3,0,0,7,5,0,0,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step51910 : Forces 14 118 12 [1,3,11,0,7,5,0,0,10,9,0,6,2] [] Required := by
  refine priced 9998 [(571,p 0x366ad435692ea92730939478c41862083102),(286,p 0x366ad435692a990730839468a41852082902),(1714,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step51911 : Forces 14 118 12 [1,3,0,11,7,5,0,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step134949 : Forces 14 118 14 [1,3,0,0,7,5,11,0,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134950 : Forces 14 118 14 [1,3,13,0,7,5,11,0,10,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step134951 : Forces 14 118 14 [1,3,0,13,7,5,11,0,10,9,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0x1b356a1ab4972907148309414420834618830c2),(166,p 0xd9ab50d5a4a928389418420a34618830c2)] ?_
  decide +kernel

theorem step134952 : Forces 14 118 14 [1,3,0,0,7,5,11,13,10,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step134953 : Forces 14 118 14 [1,3,0,0,7,5,11,0,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step90925 : Forces 14 118 13 [1,3,0,0,7,5,11,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step134949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134950⟩, step134951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134952⟩, True.intro⟩, True.intro⟩, step134953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51912 : Forces 14 118 12 [1,3,0,0,7,5,11,0,10,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step90925
  decide +kernel

theorem step51913 : Forces 14 118 12 [1,3,0,0,7,5,0,11,10,9,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51914 : Forces 14 118 12 [1,3,0,0,7,5,0,0,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28171 : Forces 14 118 11 [1,3,0,0,7,5,0,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step51909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51910⟩, step51911⟩, True.intro⟩, True.intro⟩, step51912⟩, step51913⟩, True.intro⟩, True.intro⟩, step51914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28172 : Forces 14 118 11 [1,3,0,0,7,5,0,0,0,9,10,6,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14926 : Forces 14 118 10 [1,3,0,0,7,5,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28167⟩, step28168⟩, True.intro⟩, True.intro⟩, step28169⟩, step28170⟩, step28171⟩, True.intro⟩, step28172⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
