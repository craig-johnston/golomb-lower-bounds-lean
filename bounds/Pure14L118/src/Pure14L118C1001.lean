import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22447 : Forces 14 118 10 [3,1,0,0,8,6,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step22448 : Forces 14 118 10 [3,1,9,0,8,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0xdb6daea92730939478c41862083102),(715,p 0x6d54d13c73982108),(357,p 0xcaa9a239ce),(357,p 0x2a9a239ce),(714,p 0xa5284210)] ?_
  decide +kernel

theorem step22449 : Forces 14 118 10 [3,1,0,9,8,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(208,p 0xdb6db6a92730939441c834618830c2),(417,p 0xdb6daea92730839441c834618830c2),(208,p 0xdb6dae992730839441c834618830c2),(417,p 0x36aa689e39cc)] ?_
  decide +kernel

theorem step42226 : Forces 14 118 11 [3,1,0,0,8,6,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step42227 : Forces 14 118 11 [3,1,10,0,8,6,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step42228 : Forces 14 118 11 [3,1,0,10,8,6,9,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(222,p 0x6db6d72907128309414420834618830c2),(445,p 0x6db6d72907128309414420834618828c2),(222,p 0x6db6d52507128308414420834618828c2)] ?_
  decide +kernel

theorem step42229 : Forces 14 118 11 [3,1,0,0,8,6,9,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(112,p 0x6db6cc4a0524e29261292913c718830c2),(113,p 0x6db6cc4a0524e292612929134618830c2),(112,p 0x6db6cb4a0524e292612929134618830c2),(337,p 0x36dae5250252712930f2c518820c2),(1011,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step42230 : Forces 14 118 11 [3,1,0,0,8,6,9,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x6db35492e520e250612828f34618828c2),(715,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step80703 : Forces 14 118 12 [3,1,0,0,8,6,9,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80704 : Forces 14 118 12 [3,1,11,0,8,6,9,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step80705 : Forces 14 118 12 [3,1,0,11,8,6,9,0,0,10,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x366ad46d72907148309414420834618830c2),(1,p 0x1b356a36a928389418420a34618830c2),(1,p 0x1b356a36a928389418420a2c518820c2),(2,p 0xd9ab5154c841c420c1c318818c2)] ?_
  decide +kernel

theorem step80706 : Forces 14 118 12 [3,1,0,0,8,6,9,11,0,10,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cb4a0524e292612929134618830c2),(416,p 0xd9ab515292812938d24418820c2),(834,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step80707 : Forces 14 118 12 [3,1,0,0,8,6,9,0,11,10,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x366ad435692e520e290612828f34618830c2),(371,p 0x366ad435692a520e250610828f2c518828c2),(740,p 0x6cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step80708 : Forces 14 118 12 [3,1,0,0,8,6,9,0,0,10,11,5,2] [] Required := by
  refine priced 5001 [(139,p 0xdaa4a0e210610828f34618830c2),(972,p 0x553210710830d1c318818c2),(139,p 0x990840b1c318818c2)] ?_
  decide +kernel

theorem step42231 : Forces 14 118 11 [3,1,0,0,8,6,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step80703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80704⟩, step80705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80706⟩, step80707⟩, True.intro⟩, step80708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42232 : Forces 14 118 11 [3,1,0,0,8,6,9,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step22450 : Forces 14 118 10 [3,1,0,0,8,6,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42227⟩, step42228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42229⟩, step42230⟩, step42231⟩, step42232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42233 : Forces 14 118 11 [3,1,0,0,8,6,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step42234 : Forces 14 118 11 [3,1,10,0,8,6,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step42235 : Forces 14 118 11 [3,1,0,10,8,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step42236 : Forces 14 118 11 [3,1,0,0,8,6,10,9,0,0,0,5,2] [] Required := by
  refine priced 9998 [(112,p 0x6db6cc4a0524e29261292913c718830c2),(113,p 0x6db6cc4a0524e292612929134618830c2),(112,p 0x6db6cb4a0524e292612929134618830c2),(337,p 0x36dae5250252712930f2c518820c2),(1011,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step42237 : Forces 14 118 11 [3,1,0,0,8,6,0,9,10,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step80709 : Forces 14 118 12 [3,1,0,0,8,6,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80710 : Forces 14 118 12 [3,1,11,0,8,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x366ad46cb4a0a92730839478c41862082902),(1,p 0x366ad45ca4a0990730839468a41852082102),(3,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step80711 : Forces 14 118 12 [3,1,0,11,8,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad46cb4a0a92730839441c834618830c2),(454,p 0x366ad46cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step128780 : Forces 14 118 13 [3,1,0,0,8,6,11,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128781 : Forces 14 118 13 [3,1,12,0,8,6,11,9,0,10,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1b356a365a50292714930949478c41862083102),(967,p 0x6cd5a8a94940949c68841842082102),(968,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step128782 : Forces 14 118 13 [3,1,0,12,8,6,11,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step128783 : Forces 14 118 13 [3,1,0,0,8,6,11,9,12,10,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step128784 : Forces 14 118 13 [3,1,0,0,8,6,11,9,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step80712 : Forces 14 118 12 [3,1,0,0,8,6,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step128780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128781⟩, step128782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128783⟩, True.intro⟩, step128784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80713 : Forces 14 118 12 [3,1,0,0,8,6,0,9,11,10,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step128785 : Forces 14 118 13 [3,1,0,0,8,6,0,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step128786 : Forces 14 118 13 [3,1,12,0,8,6,0,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128787 : Forces 14 118 13 [3,1,0,12,8,6,0,9,0,10,11,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step128788 : Forces 14 118 13 [3,1,0,0,8,6,12,9,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step128789 : Forces 14 118 13 [3,1,0,0,8,6,0,9,12,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step80714 : Forces 14 118 12 [3,1,0,0,8,6,0,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step128785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128786⟩, step128787⟩, True.intro⟩, True.intro⟩, step128788⟩, True.intro⟩, step128789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42238 : Forces 14 118 11 [3,1,0,0,8,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step80709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80710⟩, step80711⟩, True.intro⟩, True.intro⟩, step80712⟩, True.intro⟩, step80713⟩, True.intro⟩, step80714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80715 : Forces 14 118 12 [3,1,0,0,8,6,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80716 : Forces 14 118 12 [3,1,11,0,8,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step80717 : Forces 14 118 12 [3,1,0,11,8,6,0,9,0,0,10,5,2] [] Required := by
  refine priced 10000 [(446,p 0x1b6cd4a0a92730939441c834618830c2),(179,p 0x1b6cb4a0992730839439c834618830c2),(446,p 0xdaa4a504c839839ca24418818c2),(90,p 0x5d325282241cc1c318818c2)] ?_
  decide +kernel

theorem step80718 : Forces 14 118 12 [3,1,0,0,8,6,11,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step128790 : Forces 14 118 13 [3,1,0,0,8,6,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step128791 : Forces 14 118 13 [3,1,12,0,8,6,0,9,11,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step128792 : Forces 14 118 13 [3,1,0,12,8,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step128793 : Forces 14 118 13 [3,1,0,0,8,6,12,9,11,0,10,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48d1c318818c2)] ?_
  decide +kernel

theorem step128794 : Forces 14 118 13 [3,1,0,0,8,6,0,9,11,12,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1524e612728f34618830c2),(666,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step80719 : Forces 14 118 12 [3,1,0,0,8,6,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step128790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128791⟩, step128792⟩, True.intro⟩, True.intro⟩, step128793⟩, True.intro⟩, True.intro⟩, step128794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128795 : Forces 14 118 13 [3,1,0,0,8,6,0,9,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step128796 : Forces 14 118 13 [3,1,12,0,8,6,0,9,0,11,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step128797 : Forces 14 118 13 [3,1,0,12,8,6,0,9,0,11,10,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step128798 : Forces 14 118 13 [3,1,0,0,8,6,12,9,0,11,10,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step128799 : Forces 14 118 13 [3,1,0,0,8,6,0,9,12,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step80720 : Forces 14 118 12 [3,1,0,0,8,6,0,9,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step128795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128796⟩, step128797⟩, True.intro⟩, True.intro⟩, step128798⟩, True.intro⟩, step128799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42239 : Forces 14 118 11 [3,1,0,0,8,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step80715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80716⟩, step80717⟩, True.intro⟩, True.intro⟩, step80718⟩, True.intro⟩, step80719⟩, step80720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22451 : Forces 14 118 10 [3,1,0,0,8,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42234⟩, step42235⟩, True.intro⟩, True.intro⟩, step42236⟩, True.intro⟩, step42237⟩, step42238⟩, step42239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42240 : Forces 14 118 11 [3,1,0,0,8,6,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step42241 : Forces 14 118 11 [3,1,10,0,8,6,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step42242 : Forces 14 118 11 [3,1,0,10,8,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step42243 : Forces 14 118 11 [3,1,0,0,8,6,10,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x6db35492e520e250612828f34618828c2),(715,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step42244 : Forces 14 118 11 [3,1,0,0,8,6,0,10,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step80721 : Forces 14 118 12 [3,1,0,0,8,6,0,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step80722 : Forces 14 118 12 [3,1,11,0,8,6,0,0,9,10,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x366ad435692ea92730839478c41862083102),(2308,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step80723 : Forces 14 118 12 [3,1,0,11,8,6,0,0,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step128800 : Forces 14 118 13 [3,1,0,0,8,6,11,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128801 : Forces 14 118 13 [3,1,12,0,8,6,11,0,9,10,0,5,2] [] Required := by
  refine priced 10002 [(811,p 0x1b356a1ab497290712830941478c41862082902),(270,p 0xd96b5084202108),(811,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128802 : Forces 14 118 13 [3,1,0,12,8,6,11,0,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128803 : Forces 14 118 13 [3,1,0,0,8,6,11,12,9,10,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step128804 : Forces 14 118 13 [3,1,0,0,8,6,11,0,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step80724 : Forces 14 118 12 [3,1,0,0,8,6,11,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step128800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128801⟩, step128802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128803⟩, True.intro⟩, True.intro⟩, step128804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80725 : Forces 14 118 12 [3,1,0,0,8,6,0,11,9,10,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80726 : Forces 14 118 12 [3,1,0,0,8,6,0,0,9,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e60e728d24418820c2)] ?_
  decide +kernel

theorem step42245 : Forces 14 118 11 [3,1,0,0,8,6,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step80721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80722⟩, step80723⟩, True.intro⟩, True.intro⟩, step80724⟩, step80725⟩, True.intro⟩, True.intro⟩, step80726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80727 : Forces 14 118 12 [3,1,0,0,8,6,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step80728 : Forces 14 118 12 [3,1,11,0,8,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step80729 : Forces 14 118 12 [3,1,0,11,8,6,0,0,9,0,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x1b35492e992730839439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step80730 : Forces 14 118 12 [3,1,0,0,8,6,11,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step128805 : Forces 14 118 13 [3,1,0,0,8,6,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step128806 : Forces 14 118 13 [3,1,12,0,8,6,0,11,9,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step128807 : Forces 14 118 13 [3,1,0,12,8,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step128808 : Forces 14 118 13 [3,1,0,0,8,6,12,11,9,0,10,5,2] [] Required := by
  refine priced 10006 [(556,p 0x6cd5246a90294714a31134618830c2),(555,p 0xb94a48b1c318818c2),(556,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step128809 : Forces 14 118 13 [3,1,0,0,8,6,0,11,9,12,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1524e612728f34618830c2),(666,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step80731 : Forces 14 118 12 [3,1,0,0,8,6,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step128805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128806⟩, step128807⟩, True.intro⟩, True.intro⟩, step128808⟩, True.intro⟩, True.intro⟩, step128809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80732 : Forces 14 118 12 [3,1,0,0,8,6,0,0,9,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e60e728d24418820c2)] ?_
  decide +kernel

theorem step42246 : Forces 14 118 11 [3,1,0,0,8,6,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step80727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80728⟩, step80729⟩, True.intro⟩, True.intro⟩, step80730⟩, step80731⟩, True.intro⟩, step80732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22452 : Forces 14 118 10 [3,1,0,0,8,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42241⟩, step42242⟩, True.intro⟩, True.intro⟩, step42243⟩, step42244⟩, True.intro⟩, step42245⟩, step42246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42247 : Forces 14 118 11 [3,1,0,0,8,6,0,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step42248 : Forces 14 118 11 [3,1,10,0,8,6,0,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step42249 : Forces 14 118 11 [3,1,0,10,8,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 9997 [(196,p 0x6cd5a8daea92730839439c834618828c2),(588,p 0x6cd5a8daea92730839439c834518828c2),(196,p 0x6cd5a8caa990730839439c834518828c2),(589,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step80733 : Forces 14 118 12 [3,1,0,0,8,6,10,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step80734 : Forces 14 118 12 [3,1,11,0,8,6,10,0,0,9,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad46d7290712830841478c41862082902),(476,p 0x366ad45d5250710830841468a41852082902),(1905,p 0x2d6b264210)] ?_
  decide +kernel

theorem step80735 : Forces 14 118 12 [3,1,0,11,8,6,10,0,0,9,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x366ad46d72907148309414420834618830c2),(1,p 0x1b356a36a928389418420a34618830c2),(1,p 0x1b356a36a928389418420a2c518820c2),(2,p 0xd9ab5154c841c420c1c318818c2)] ?_
  decide +kernel

theorem step128810 : Forces 14 118 13 [3,1,0,0,8,6,10,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128811 : Forces 14 118 13 [3,1,12,0,8,6,10,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step128812 : Forces 14 118 13 [3,1,0,12,8,6,10,11,0,9,0,5,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step128813 : Forces 14 118 13 [3,1,0,0,8,6,10,11,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step128814 : Forces 14 118 13 [3,1,0,0,8,6,10,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step80736 : Forces 14 118 12 [3,1,0,0,8,6,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step128810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128811⟩, step128812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128813⟩, True.intro⟩, step128814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128815 : Forces 14 118 13 [3,1,0,0,8,6,10,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128816 : Forces 14 118 13 [3,1,12,0,8,6,10,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step128817 : Forces 14 118 13 [3,1,0,12,8,6,10,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step128818 : Forces 14 118 13 [3,1,0,0,8,6,10,12,11,9,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step128819 : Forces 14 118 13 [3,1,0,0,8,6,10,0,11,9,12,5,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e250610828f2c518820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step80737 : Forces 14 118 12 [3,1,0,0,8,6,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step128815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128816⟩, step128817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128818⟩, True.intro⟩, True.intro⟩, step128819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80738 : Forces 14 118 12 [3,1,0,0,8,6,10,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42250 : Forces 14 118 11 [3,1,0,0,8,6,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step80733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80734⟩, step80735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80736⟩, step80737⟩, True.intro⟩, step80738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80739 : Forces 14 118 12 [3,1,0,0,8,6,0,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step80740 : Forces 14 118 12 [3,1,11,0,8,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x366ad46cb4a0a92730839478c41862082902),(1,p 0x366ad45ca4a0990730839468a41852082102),(3,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step80741 : Forces 14 118 12 [3,1,0,11,8,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad46cb4a0a92730839441c834618830c2),(454,p 0x366ad46cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step128820 : Forces 14 118 13 [3,1,0,0,8,6,11,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step128821 : Forces 14 118 13 [3,1,12,0,8,6,11,10,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1b356a365a50292714930949478c41862083102),(967,p 0x6cd5a8a94940949c68841842082102),(968,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step128822 : Forces 14 118 13 [3,1,0,12,8,6,11,10,0,9,0,5,2] [] Required := by
  refine priced 42 [(2,p 0xd9ab51b352814938a4984a4a3c618830c2),(2,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2)] ?_
  decide +kernel

theorem step128823 : Forces 14 118 13 [3,1,0,0,8,6,11,10,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step128824 : Forces 14 118 13 [3,1,0,0,8,6,11,10,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step80742 : Forces 14 118 12 [3,1,0,0,8,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step128820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128821⟩, step128822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128823⟩, True.intro⟩, step128824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80743 : Forces 14 118 12 [3,1,0,0,8,6,0,10,11,9,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80744 : Forces 14 118 12 [3,1,0,0,8,6,0,10,0,9,11,5,2] [] Required := by
  refine priced 9999 [(172,p 0xd9a941524e612729134618830c2),(345,p 0xd96941324e610728f34618828c2),(690,p 0xa9294111ce60e728d1c318818c2),(690,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step42251 : Forces 14 118 11 [3,1,0,0,8,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step80739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80740⟩, step80741⟩, True.intro⟩, True.intro⟩, step80742⟩, True.intro⟩, step80743⟩, True.intro⟩, step80744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80745 : Forces 14 118 12 [3,1,0,0,8,6,0,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step80746 : Forces 14 118 12 [3,1,11,0,8,6,0,0,10,9,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x366ad435692ea92730839478c41862083102),(2308,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step80747 : Forces 14 118 12 [3,1,0,11,8,6,0,0,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step128825 : Forces 14 118 13 [3,1,0,0,8,6,11,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128826 : Forces 14 118 13 [3,1,12,0,8,6,11,0,10,9,0,5,2] [] Required := by
  refine priced 10002 [(811,p 0x1b356a1ab497290712830941478c41862082902),(270,p 0xd96b5084202108),(811,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128827 : Forces 14 118 13 [3,1,0,12,8,6,11,0,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128828 : Forces 14 118 13 [3,1,0,0,8,6,11,12,10,9,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step128829 : Forces 14 118 13 [3,1,0,0,8,6,11,0,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step80748 : Forces 14 118 12 [3,1,0,0,8,6,11,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step128825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128826⟩, step128827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128828⟩, True.intro⟩, True.intro⟩, step128829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80749 : Forces 14 118 12 [3,1,0,0,8,6,0,11,10,9,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80750 : Forces 14 118 12 [3,1,0,0,8,6,0,0,10,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step42252 : Forces 14 118 11 [3,1,0,0,8,6,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step80745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80746⟩, step80747⟩, True.intro⟩, True.intro⟩, step80748⟩, step80749⟩, True.intro⟩, True.intro⟩, step80750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42253 : Forces 14 118 11 [3,1,0,0,8,6,0,0,0,9,10,5,2] [] Required := by
  refine priced 10001 [(175,p 0x1b55320e610728f34618830c2),(878,p 0x1b55120e60e728d24418820c2),(701,p 0x154d120e60e728d1c318818c2),(176,p 0x154511ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step22453 : Forces 14 118 10 [3,1,0,0,8,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step42247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42248⟩, step42249⟩, True.intro⟩, True.intro⟩, step42250⟩, step42251⟩, step42252⟩, True.intro⟩, step42253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22454 : Forces 14 118 10 [3,1,0,0,8,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step12134 : Forces 14 118 9 [3,1,0,0,8,6,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22448⟩, step22449⟩, True.intro⟩, True.intro⟩, step22450⟩, step22451⟩, step22452⟩, step22453⟩, step22454⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
