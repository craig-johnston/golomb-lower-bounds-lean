import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33128 : Forces 14 118 11 [1,3,9,0,0,8,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step33129 : Forces 14 118 11 [1,3,9,10,0,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b5154d11ce61a2948),(1,p 0x1344739c294a)] ?_
  decide +kernel

theorem step63264 : Forces 14 118 12 [1,3,9,0,10,8,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step63265 : Forces 14 118 12 [1,3,9,11,10,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step167438 : Forces 14 118 15 [1,3,9,0,10,8,11,0,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step167439 : Forces 14 118 15 [1,3,9,14,10,8,11,0,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51554941c420c)] ?_
  decide +kernel

theorem step177201 : Forces 14 118 16 [1,3,9,0,10,8,11,14,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177202 : Forces 14 118 16 [1,3,9,15,10,8,11,14,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step177203 : Forces 14 118 16 [1,3,9,0,10,8,11,14,15,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 29 ?_
  decide +kernel

theorem step177204 : Forces 14 118 16 [1,3,9,0,10,8,11,14,0,6,15,5,2] [] Required := by
  refine priced 10001 [(833,p 0x54a4a068a41842082102),(834,p 0x54a4a058841842082102)] ?_
  decide +kernel

theorem step167440 : Forces 14 118 15 [1,3,9,0,10,8,11,14,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177203⟩, True.intro⟩, step177204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177205 : Forces 14 118 16 [1,3,9,0,10,8,11,0,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177206 : Forces 14 118 16 [1,3,9,15,10,8,11,0,14,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad254841c420c)] ?_
  decide +kernel

theorem step177207 : Forces 14 118 16 [1,3,9,0,10,8,11,15,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 29 ?_
  decide +kernel

theorem step177208 : Forces 14 118 16 [1,3,9,0,10,8,11,0,14,6,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step167441 : Forces 14 118 15 [1,3,9,0,10,8,11,0,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step177205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177207⟩, True.intro⟩, True.intro⟩, step177208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167442 : Forces 14 118 15 [1,3,9,0,10,8,11,0,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step148764 : Forces 14 118 14 [1,3,9,0,10,8,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167440⟩, step167441⟩, True.intro⟩, step167442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109908 : Forces 14 118 13 [1,3,9,0,10,8,11,0,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step148764
  decide +kernel

theorem step63266 : Forces 14 118 12 [1,3,9,0,10,8,11,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step109908
  decide +kernel

theorem step167443 : Forces 14 118 15 [1,3,9,0,10,8,0,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step167444 : Forces 14 118 15 [1,3,9,14,10,8,0,11,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step177209 : Forces 14 118 16 [1,3,9,0,10,8,14,11,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177210 : Forces 14 118 16 [1,3,9,15,10,8,14,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step177211 : Forces 14 118 16 [1,3,9,0,10,8,14,11,15,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step177212 : Forces 14 118 16 [1,3,9,0,10,8,14,11,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step167445 : Forces 14 118 15 [1,3,9,0,10,8,14,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177211⟩, True.intro⟩, step177212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177213 : Forces 14 118 16 [1,3,9,0,10,8,0,11,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177214 : Forces 14 118 16 [1,3,9,15,10,8,0,11,14,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step183000 : Forces 14 118 17 [1,3,9,0,10,8,15,11,14,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183001 : Forces 14 118 17 [1,3,9,16,10,8,15,11,14,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step183002 : Forces 14 118 17 [1,3,9,0,10,8,15,11,14,6,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step177215 : Forces 14 118 16 [1,3,9,0,10,8,15,11,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step183000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177216 : Forces 14 118 16 [1,3,9,0,10,8,0,11,14,6,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step167446 : Forces 14 118 15 [1,3,9,0,10,8,0,11,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step177213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177214⟩, True.intro⟩, True.intro⟩, step177215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167447 : Forces 14 118 15 [1,3,9,0,10,8,0,11,0,6,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x5ca4a0890730739458841842082102)] ?_
  decide +kernel

theorem step148765 : Forces 14 118 14 [1,3,9,0,10,8,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167444⟩, True.intro⟩, True.intro⟩, step167445⟩, True.intro⟩, step167446⟩, True.intro⟩, step167447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109909 : Forces 14 118 13 [1,3,9,0,10,8,0,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step148765
  decide +kernel

theorem step63267 : Forces 14 118 12 [1,3,9,0,10,8,0,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step109909
  decide +kernel

theorem step63268 : Forces 14 118 12 [1,3,9,0,10,8,0,0,11,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad644739c2108)] ?_
  decide +kernel

theorem step63269 : Forces 14 118 12 [1,3,9,0,10,8,0,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step33130 : Forces 14 118 11 [1,3,9,0,10,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63265⟩, True.intro⟩, True.intro⟩, step63266⟩, step63267⟩, step63268⟩, True.intro⟩, step63269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63270 : Forces 14 118 12 [1,3,9,0,0,8,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step63271 : Forces 14 118 12 [1,3,9,11,0,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad455321071a2948),(5000,p 0x4c8420294a)] ?_
  decide +kernel

theorem step167448 : Forces 14 118 15 [1,3,9,0,11,8,10,0,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step167449 : Forces 14 118 15 [1,3,9,14,11,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51554941c420c)] ?_
  decide +kernel

theorem step177217 : Forces 14 118 16 [1,3,9,0,11,8,10,14,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177218 : Forces 14 118 16 [1,3,9,15,11,8,10,14,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step177219 : Forces 14 118 16 [1,3,9,0,11,8,10,14,15,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 29 ?_
  decide +kernel

theorem step177220 : Forces 14 118 16 [1,3,9,0,11,8,10,14,0,6,15,5,2] [] Required := by
  refine priced 10001 [(833,p 0x54a4a068a41842082102),(834,p 0x54a4a058841842082102)] ?_
  decide +kernel

theorem step167450 : Forces 14 118 15 [1,3,9,0,11,8,10,14,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177219⟩, True.intro⟩, step177220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177221 : Forces 14 118 16 [1,3,9,0,11,8,10,0,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177222 : Forces 14 118 16 [1,3,9,15,11,8,10,0,14,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a26420e)] ?_
  decide +kernel

theorem step177223 : Forces 14 118 16 [1,3,9,0,11,8,10,15,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 29 ?_
  decide +kernel

theorem step177224 : Forces 14 118 16 [1,3,9,0,11,8,10,0,14,6,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step167451 : Forces 14 118 15 [1,3,9,0,11,8,10,0,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step177221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177223⟩, True.intro⟩, True.intro⟩, step177224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167452 : Forces 14 118 15 [1,3,9,0,11,8,10,0,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step148766 : Forces 14 118 14 [1,3,9,0,11,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167450⟩, step167451⟩, True.intro⟩, step167452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109910 : Forces 14 118 13 [1,3,9,0,11,8,10,0,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step148766
  decide +kernel

theorem step63272 : Forces 14 118 12 [1,3,9,0,11,8,10,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step109910
  decide +kernel

theorem step63273 : Forces 14 118 12 [1,3,9,0,0,8,10,11,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529281e58841842082102),(1666,p 0x2529162108),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step63274 : Forces 14 118 12 [1,3,9,0,0,8,10,0,11,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step63275 : Forces 14 118 12 [1,3,9,0,0,8,10,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step33131 : Forces 14 118 11 [1,3,9,0,0,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63271⟩, step63272⟩, True.intro⟩, True.intro⟩, step63273⟩, step63274⟩, True.intro⟩, step63275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63276 : Forces 14 118 12 [1,3,9,0,0,8,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step63277 : Forces 14 118 12 [1,3,9,11,0,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x366ad454a4a0990730f18a40a51852882942),(833,p 0x6cb5a8a94941120e61a2948),(278,p 0x94a4294a)] ?_
  decide +kernel

theorem step167453 : Forces 14 118 15 [1,3,9,0,11,8,0,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step167454 : Forces 14 118 15 [1,3,9,14,11,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step177225 : Forces 14 118 16 [1,3,9,0,11,8,14,10,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177226 : Forces 14 118 16 [1,3,9,15,11,8,14,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step183003 : Forces 14 118 17 [1,3,9,0,11,8,14,10,15,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183004 : Forces 14 118 17 [1,3,9,16,11,8,14,10,15,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step183005 : Forces 14 118 17 [1,3,9,0,11,8,14,10,15,6,16,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step177227 : Forces 14 118 16 [1,3,9,0,11,8,14,10,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step183003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177228 : Forces 14 118 16 [1,3,9,0,11,8,14,10,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step167455 : Forces 14 118 15 [1,3,9,0,11,8,14,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177227⟩, True.intro⟩, step177228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177229 : Forces 14 118 16 [1,3,9,0,11,8,0,10,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177230 : Forces 14 118 16 [1,3,9,15,11,8,0,10,14,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step183006 : Forces 14 118 17 [1,3,9,0,11,8,15,10,14,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183007 : Forces 14 118 17 [1,3,9,16,11,8,15,10,14,6,0,5,2] [] Required := by
  refine collision 1 5 6 9 39 ?_
  decide +kernel

theorem step183008 : Forces 14 118 17 [1,3,9,0,11,8,15,10,14,6,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step177231 : Forces 14 118 16 [1,3,9,0,11,8,15,10,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step183006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177232 : Forces 14 118 16 [1,3,9,0,11,8,0,10,14,6,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step167456 : Forces 14 118 15 [1,3,9,0,11,8,0,10,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step177229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177230⟩, True.intro⟩, True.intro⟩, step177231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167457 : Forces 14 118 15 [1,3,9,0,11,8,0,10,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step148767 : Forces 14 118 14 [1,3,9,0,11,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167454⟩, True.intro⟩, True.intro⟩, step167455⟩, True.intro⟩, step167456⟩, True.intro⟩, step167457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109911 : Forces 14 118 13 [1,3,9,0,11,8,0,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step148767
  decide +kernel

theorem step63278 : Forces 14 118 12 [1,3,9,0,11,8,0,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step109911
  decide +kernel

theorem step63279 : Forces 14 118 12 [1,3,9,0,0,8,11,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529281e58841842082102),(1666,p 0x2529162108),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step63280 : Forces 14 118 12 [1,3,9,0,0,8,0,10,11,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step63281 : Forces 14 118 12 [1,3,9,0,0,8,0,10,0,6,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step33132 : Forces 14 118 11 [1,3,9,0,0,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63277⟩, step63278⟩, True.intro⟩, step63279⟩, True.intro⟩, step63280⟩, True.intro⟩, step63281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33133 : Forces 14 118 11 [1,3,9,0,0,8,0,0,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step33134 : Forces 14 118 11 [1,3,9,0,0,8,0,0,0,6,10,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x174d11ce61e58841842082102),(1666,p 0x1344f1ce61a2108)] ?_
  decide +kernel

theorem step17609 : Forces 14 118 10 [1,3,9,0,0,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33129⟩, step33130⟩, True.intro⟩, step33131⟩, step33132⟩, step33133⟩, True.intro⟩, step33134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33135 : Forces 14 118 11 [1,3,0,9,0,8,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step33136 : Forces 14 118 11 [1,3,10,9,0,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b5154d11ce61a2948),(1,p 0x1344739c294a)] ?_
  decide +kernel

theorem step63282 : Forces 14 118 12 [1,3,0,9,10,8,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step63283 : Forces 14 118 12 [1,3,11,9,10,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step63284 : Forces 14 118 12 [1,3,0,9,10,8,11,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step109912 : Forces 14 118 13 [1,3,0,9,10,8,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109913 : Forces 14 118 13 [1,3,12,9,10,8,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148768 : Forces 14 118 14 [1,3,0,9,10,8,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148769 : Forces 14 118 14 [1,3,13,9,10,8,12,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step148770 : Forces 14 118 14 [1,3,0,9,10,8,12,11,13,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step148771 : Forces 14 118 14 [1,3,0,9,10,8,12,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109914 : Forces 14 118 13 [1,3,0,9,10,8,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148770⟩, True.intro⟩, step148771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109915 : Forces 14 118 13 [1,3,0,9,10,8,0,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step109916 : Forces 14 118 13 [1,3,0,9,10,8,0,11,0,6,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step63285 : Forces 14 118 12 [1,3,0,9,10,8,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109914⟩, True.intro⟩, step109915⟩, True.intro⟩, step109916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63286 : Forces 14 118 12 [1,3,0,9,10,8,0,0,11,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step63287 : Forces 14 118 12 [1,3,0,9,10,8,0,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step33137 : Forces 14 118 11 [1,3,0,9,10,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63284⟩, step63285⟩, step63286⟩, True.intro⟩, step63287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63288 : Forces 14 118 12 [1,3,0,9,0,8,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109917 : Forces 14 118 13 [1,3,11,9,0,8,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step109918 : Forces 14 118 13 [1,3,11,9,12,8,10,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step148772 : Forces 14 118 14 [1,3,11,9,0,8,10,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step148773 : Forces 14 118 14 [1,3,11,9,13,8,10,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step183009 : Forces 14 118 17 [1,3,11,9,0,8,10,12,13,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step183010 : Forces 14 118 17 [1,3,11,9,16,8,10,12,13,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step183011 : Forces 14 118 17 [1,3,11,9,0,8,10,12,13,6,16,5,2] [] Required := by
  refine collision 1 4 10 13 23 ?_
  decide +kernel

theorem step177233 : Forces 14 118 16 [1,3,11,9,0,8,10,12,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step183009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167458 : Forces 14 118 15 [1,3,11,9,0,8,10,12,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177233
  decide +kernel

theorem step148774 : Forces 14 118 14 [1,3,11,9,0,8,10,12,13,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167458
  decide +kernel

theorem step148775 : Forces 14 118 14 [1,3,11,9,0,8,10,12,0,6,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step109919 : Forces 14 118 13 [1,3,11,9,0,8,10,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148774⟩, True.intro⟩, step148775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109920 : Forces 14 118 13 [1,3,11,9,0,8,10,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step109921 : Forces 14 118 13 [1,3,11,9,0,8,10,0,0,6,12,5,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step63289 : Forces 14 118 12 [1,3,11,9,0,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109918⟩, True.intro⟩, True.intro⟩, step109919⟩, step109920⟩, True.intro⟩, step109921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109922 : Forces 14 118 13 [1,3,0,9,11,8,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step109923 : Forces 14 118 13 [1,3,12,9,11,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step148776 : Forces 14 118 14 [1,3,0,9,11,8,10,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148777 : Forces 14 118 14 [1,3,13,9,11,8,10,12,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step148778 : Forces 14 118 14 [1,3,0,9,11,8,10,12,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step148779 : Forces 14 118 14 [1,3,0,9,11,8,10,12,0,6,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step109924 : Forces 14 118 13 [1,3,0,9,11,8,10,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148778⟩, True.intro⟩, step148779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109925 : Forces 14 118 13 [1,3,0,9,11,8,10,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step109926 : Forces 14 118 13 [1,3,0,9,11,8,10,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63290 : Forces 14 118 12 [1,3,0,9,11,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109924⟩, step109925⟩, True.intro⟩, step109926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109927 : Forces 14 118 13 [1,3,0,9,0,8,10,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109928 : Forces 14 118 13 [1,3,12,9,0,8,10,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step109929 : Forces 14 118 13 [1,3,0,9,12,8,10,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step109930 : Forces 14 118 13 [1,3,0,9,0,8,10,11,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step109931 : Forces 14 118 13 [1,3,0,9,0,8,10,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step63291 : Forces 14 118 12 [1,3,0,9,0,8,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109928⟩, True.intro⟩, step109929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109930⟩, True.intro⟩, step109931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109932 : Forces 14 118 13 [1,3,0,9,0,8,10,0,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step148780 : Forces 14 118 14 [1,3,12,9,0,8,10,0,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step148781 : Forces 14 118 14 [1,3,12,9,13,8,10,0,11,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step148782 : Forces 14 118 14 [1,3,12,9,0,8,10,13,11,6,0,5,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step148783 : Forces 14 118 14 [1,3,12,9,0,8,10,0,11,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step109933 : Forces 14 118 13 [1,3,12,9,0,8,10,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148781⟩, True.intro⟩, True.intro⟩, step148782⟩, True.intro⟩, True.intro⟩, step148783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148784 : Forces 14 118 14 [1,3,0,9,12,8,10,0,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step148785 : Forces 14 118 14 [1,3,13,9,12,8,10,0,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148786 : Forces 14 118 14 [1,3,0,9,12,8,10,13,11,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step148787 : Forces 14 118 14 [1,3,0,9,12,8,10,0,11,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109934 : Forces 14 118 13 [1,3,0,9,12,8,10,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148786⟩, True.intro⟩, True.intro⟩, step148787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148788 : Forces 14 118 14 [1,3,0,9,0,8,10,12,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148789 : Forces 14 118 14 [1,3,13,9,0,8,10,12,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148790 : Forces 14 118 14 [1,3,0,9,13,8,10,12,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step148791 : Forces 14 118 14 [1,3,0,9,0,8,10,12,11,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step109935 : Forces 14 118 13 [1,3,0,9,0,8,10,12,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148789⟩, True.intro⟩, step148790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109936 : Forces 14 118 13 [1,3,0,9,0,8,10,0,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63292 : Forces 14 118 12 [1,3,0,9,0,8,10,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109933⟩, True.intro⟩, step109934⟩, True.intro⟩, True.intro⟩, step109935⟩, True.intro⟩, True.intro⟩, step109936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63293 : Forces 14 118 12 [1,3,0,9,0,8,10,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step33138 : Forces 14 118 11 [1,3,0,9,0,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63289⟩, True.intro⟩, step63290⟩, True.intro⟩, True.intro⟩, step63291⟩, step63292⟩, True.intro⟩, step63293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63294 : Forces 14 118 12 [1,3,0,9,0,8,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step109937 : Forces 14 118 13 [1,3,11,9,0,8,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step109938 : Forces 14 118 13 [1,3,11,9,12,8,0,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step109939 : Forces 14 118 13 [1,3,11,9,0,8,12,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step148792 : Forces 14 118 14 [1,3,11,9,0,8,0,10,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step148793 : Forces 14 118 14 [1,3,11,9,13,8,0,10,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step148794 : Forces 14 118 14 [1,3,11,9,0,8,13,10,12,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step148795 : Forces 14 118 14 [1,3,11,9,0,8,0,10,12,6,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step109940 : Forces 14 118 13 [1,3,11,9,0,8,0,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148793⟩, True.intro⟩, step148794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109941 : Forces 14 118 13 [1,3,11,9,0,8,0,10,0,6,12,5,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step63295 : Forces 14 118 12 [1,3,11,9,0,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109938⟩, True.intro⟩, step109939⟩, True.intro⟩, step109940⟩, True.intro⟩, step109941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109942 : Forces 14 118 13 [1,3,0,9,11,8,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109943 : Forces 14 118 13 [1,3,12,9,11,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step109944 : Forces 14 118 13 [1,3,0,9,11,8,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step109945 : Forces 14 118 13 [1,3,0,9,11,8,0,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step109946 : Forces 14 118 13 [1,3,0,9,11,8,0,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63296 : Forces 14 118 12 [1,3,0,9,11,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109944⟩, True.intro⟩, step109945⟩, True.intro⟩, step109946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109947 : Forces 14 118 13 [1,3,0,9,0,8,11,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109948 : Forces 14 118 13 [1,3,12,9,0,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step109949 : Forces 14 118 13 [1,3,0,9,12,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148796 : Forces 14 118 14 [1,3,0,9,0,8,11,10,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148797 : Forces 14 118 14 [1,3,13,9,0,8,11,10,12,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step148798 : Forces 14 118 14 [1,3,0,9,13,8,11,10,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step148799 : Forces 14 118 14 [1,3,0,9,0,8,11,10,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step109950 : Forces 14 118 13 [1,3,0,9,0,8,11,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148797⟩, True.intro⟩, step148798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109951 : Forces 14 118 13 [1,3,0,9,0,8,11,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63297 : Forces 14 118 12 [1,3,0,9,0,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109948⟩, True.intro⟩, step109949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109950⟩, True.intro⟩, step109951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109952 : Forces 14 118 13 [1,3,0,9,0,8,0,10,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109953 : Forces 14 118 13 [1,3,12,9,0,8,0,10,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step109954 : Forces 14 118 13 [1,3,0,9,12,8,0,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step148800 : Forces 14 118 14 [1,3,0,9,0,8,12,10,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148801 : Forces 14 118 14 [1,3,13,9,0,8,12,10,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step148802 : Forces 14 118 14 [1,3,0,9,13,8,12,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step148803 : Forces 14 118 14 [1,3,0,9,0,8,12,10,11,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109955 : Forces 14 118 13 [1,3,0,9,0,8,12,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step148800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148801⟩, True.intro⟩, step148802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109956 : Forces 14 118 13 [1,3,0,9,0,8,0,10,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63298 : Forces 14 118 12 [1,3,0,9,0,8,0,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step109952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109953⟩, True.intro⟩, step109954⟩, True.intro⟩, step109955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63299 : Forces 14 118 12 [1,3,0,9,0,8,0,10,0,6,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xb94941120e61e314824418820c2),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step33139 : Forces 14 118 11 [1,3,0,9,0,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63295⟩, True.intro⟩, step63296⟩, True.intro⟩, step63297⟩, True.intro⟩, step63298⟩, True.intro⟩, step63299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63300 : Forces 14 118 12 [1,3,0,9,0,8,0,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step109957 : Forces 14 118 13 [1,3,11,9,0,8,0,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step109958 : Forces 14 118 13 [1,3,11,9,12,8,0,0,10,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step109959 : Forces 14 118 13 [1,3,11,9,0,8,12,0,10,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step148804 : Forces 14 118 14 [1,3,11,9,0,8,0,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step148805 : Forces 14 118 14 [1,3,11,9,13,8,0,12,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step185655 : Forces 14 118 18 [1,3,11,9,0,8,13,12,10,6,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step185656 : Forces 14 118 18 [1,3,11,9,17,8,13,12,10,6,0,5,2] [] Required := by
  refine collision 0 5 6 10 41 ?_
  decide +kernel

theorem step185657 : Forces 14 118 18 [1,3,11,9,0,8,13,12,10,6,17,5,2] [] Required := by
  refine collision 0 4 10 13 24 ?_
  decide +kernel

theorem step183012 : Forces 14 118 17 [1,3,11,9,0,8,13,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step185655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177234 : Forces 14 118 16 [1,3,11,9,0,8,13,12,10,6,0,5,2] [] Required := by
  refine advance 8 10 ?_ step183012
  decide +kernel

theorem step167459 : Forces 14 118 15 [1,3,11,9,0,8,13,12,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177234
  decide +kernel

theorem step148806 : Forces 14 118 14 [1,3,11,9,0,8,13,12,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167459
  decide +kernel

theorem step148807 : Forces 14 118 14 [1,3,11,9,0,8,0,12,10,6,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step109960 : Forces 14 118 13 [1,3,11,9,0,8,0,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148805⟩, True.intro⟩, step148806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109961 : Forces 14 118 13 [1,3,11,9,0,8,0,0,10,6,12,5,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step63301 : Forces 14 118 12 [1,3,11,9,0,8,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109958⟩, True.intro⟩, step109959⟩, step109960⟩, True.intro⟩, True.intro⟩, step109961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63302 : Forces 14 118 12 [1,3,0,9,11,8,0,0,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step109962 : Forces 14 118 13 [1,3,0,9,0,8,11,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109963 : Forces 14 118 13 [1,3,12,9,0,8,11,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step148808 : Forces 14 118 14 [1,3,0,9,12,8,11,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step148809 : Forces 14 118 14 [1,3,13,9,12,8,11,0,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148810 : Forces 14 118 14 [1,3,0,9,12,8,11,13,10,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step148811 : Forces 14 118 14 [1,3,0,9,12,8,11,0,10,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109964 : Forces 14 118 13 [1,3,0,9,12,8,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148810⟩, True.intro⟩, True.intro⟩, step148811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148812 : Forces 14 118 14 [1,3,0,9,0,8,11,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148813 : Forces 14 118 14 [1,3,13,9,0,8,11,12,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148814 : Forces 14 118 14 [1,3,0,9,13,8,11,12,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step148815 : Forces 14 118 14 [1,3,0,9,0,8,11,12,10,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step109965 : Forces 14 118 13 [1,3,0,9,0,8,11,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148813⟩, True.intro⟩, step148814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109966 : Forces 14 118 13 [1,3,0,9,0,8,11,0,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63303 : Forces 14 118 12 [1,3,0,9,0,8,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109963⟩, True.intro⟩, step109964⟩, True.intro⟩, True.intro⟩, step109965⟩, True.intro⟩, True.intro⟩, step109966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109967 : Forces 14 118 13 [1,3,0,9,0,8,0,11,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109968 : Forces 14 118 13 [1,3,12,9,0,8,0,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step109969 : Forces 14 118 13 [1,3,0,9,12,8,0,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step148816 : Forces 14 118 14 [1,3,0,9,0,8,12,11,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148817 : Forces 14 118 14 [1,3,13,9,0,8,12,11,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148818 : Forces 14 118 14 [1,3,0,9,13,8,12,11,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step148819 : Forces 14 118 14 [1,3,0,9,0,8,12,11,10,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109970 : Forces 14 118 13 [1,3,0,9,0,8,12,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148817⟩, True.intro⟩, step148818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109971 : Forces 14 118 13 [1,3,0,9,0,8,0,11,10,6,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step63304 : Forces 14 118 12 [1,3,0,9,0,8,0,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step109967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109968⟩, True.intro⟩, step109969⟩, True.intro⟩, step109970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63305 : Forces 14 118 12 [1,3,0,9,0,8,0,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33140 : Forces 14 118 11 [1,3,0,9,0,8,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63301⟩, True.intro⟩, step63302⟩, True.intro⟩, step63303⟩, step63304⟩, True.intro⟩, True.intro⟩, step63305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33141 : Forces 14 118 11 [1,3,0,9,0,8,0,0,0,6,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step17610 : Forces 14 118 10 [1,3,0,9,0,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33136⟩, True.intro⟩, step33137⟩, True.intro⟩, step33138⟩, step33139⟩, step33140⟩, True.intro⟩, step33141⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
