import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33212 : Forces 14 118 11 [1,3,9,0,0,0,0,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step33213 : Forces 14 118 11 [1,3,9,10,0,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x6cd5a8b94941544f18a40a51852882942),(322,p 0x6cd5a8a94941344d18a40a51852882942),(968,p 0xd9ab51529282289a2948),(2258,p 0x94a479a294a)] ?_
  decide +kernel

theorem step63564 : Forces 14 118 12 [1,3,9,0,10,0,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step63565 : Forces 14 118 12 [1,3,9,11,10,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step167555 : Forces 14 118 15 [1,3,9,0,10,11,0,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step167556 : Forces 14 118 15 [1,3,9,14,10,11,0,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step177335 : Forces 14 118 16 [1,3,9,0,10,11,14,8,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177336 : Forces 14 118 16 [1,3,9,15,10,11,14,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step177337 : Forces 14 118 16 [1,3,9,0,10,11,14,8,15,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177338 : Forces 14 118 16 [1,3,9,0,10,11,14,8,0,6,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step167557 : Forces 14 118 15 [1,3,9,0,10,11,14,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177337⟩, True.intro⟩, step177338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177339 : Forces 14 118 16 [1,3,9,0,10,11,0,8,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177340 : Forces 14 118 16 [1,3,9,15,10,11,0,8,14,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step183072 : Forces 14 118 17 [1,3,9,0,10,11,15,8,14,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183073 : Forces 14 118 17 [1,3,9,16,10,11,15,8,14,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step183074 : Forces 14 118 17 [1,3,9,0,10,11,15,8,14,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177341 : Forces 14 118 16 [1,3,9,0,10,11,15,8,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step183072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177342 : Forces 14 118 16 [1,3,9,0,10,11,0,8,14,6,15,5,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step167558 : Forces 14 118 15 [1,3,9,0,10,11,0,8,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step177339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177340⟩, True.intro⟩, True.intro⟩, step177341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167559 : Forces 14 118 15 [1,3,9,0,10,11,0,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step149253 : Forces 14 118 14 [1,3,9,0,10,11,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167556⟩, True.intro⟩, True.intro⟩, step167557⟩, True.intro⟩, step167558⟩, True.intro⟩, step167559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110500 : Forces 14 118 13 [1,3,9,0,10,11,0,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step149253
  decide +kernel

theorem step63566 : Forces 14 118 12 [1,3,9,0,10,11,0,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step110500
  decide +kernel

theorem step167560 : Forces 14 118 15 [1,3,9,0,10,0,11,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step167561 : Forces 14 118 15 [1,3,9,14,10,0,11,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step177343 : Forces 14 118 16 [1,3,9,0,10,14,11,8,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177344 : Forces 14 118 16 [1,3,9,15,10,14,11,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step183075 : Forces 14 118 17 [1,3,9,0,10,14,11,8,15,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183076 : Forces 14 118 17 [1,3,9,16,10,14,11,8,15,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step183077 : Forces 14 118 17 [1,3,9,0,10,14,11,8,15,6,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step177345 : Forces 14 118 16 [1,3,9,0,10,14,11,8,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step183075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177346 : Forces 14 118 16 [1,3,9,0,10,14,11,8,0,6,15,5,2] [] Required := by
  refine priced 5 [(1,p 0xa94940949c58841842082102)] ?_
  decide +kernel

theorem step167562 : Forces 14 118 15 [1,3,9,0,10,14,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177345⟩, True.intro⟩, step177346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167563 : Forces 14 118 15 [1,3,9,0,10,0,11,8,14,6,0,5,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a85ad244731458a41852082902),(715,p 0x6cd5a85ad244731458a41842082102)] ?_
  decide +kernel

theorem step167564 : Forces 14 118 15 [1,3,9,0,10,0,11,8,0,6,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step149254 : Forces 14 118 14 [1,3,9,0,10,0,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167561⟩, True.intro⟩, step167562⟩, True.intro⟩, True.intro⟩, step167563⟩, True.intro⟩, step167564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110501 : Forces 14 118 13 [1,3,9,0,10,0,11,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step149254
  decide +kernel

theorem step63567 : Forces 14 118 12 [1,3,9,0,10,0,11,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step110501
  decide +kernel

theorem step63568 : Forces 14 118 12 [1,3,9,0,10,0,0,8,11,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468a41852082902),(1,p 0x3c63182108),(1,p 0x318c)] ?_
  decide +kernel

theorem step63569 : Forces 14 118 12 [1,3,9,0,10,0,0,8,0,6,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step33214 : Forces 14 118 11 [1,3,9,0,10,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63565⟩, True.intro⟩, step63566⟩, step63567⟩, True.intro⟩, step63568⟩, True.intro⟩, step63569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63570 : Forces 14 118 12 [1,3,9,0,0,10,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step63571 : Forces 14 118 12 [1,3,9,11,0,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x366ad454a4a0990730f18a40a51852882942),(833,p 0x6cb5a8a94941120e61a2948),(278,p 0x94a4294a)] ?_
  decide +kernel

theorem step167565 : Forces 14 118 15 [1,3,9,0,11,10,0,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step167566 : Forces 14 118 15 [1,3,9,14,11,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step177347 : Forces 14 118 16 [1,3,9,0,11,10,14,8,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177348 : Forces 14 118 16 [1,3,9,15,11,10,14,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step177349 : Forces 14 118 16 [1,3,9,0,11,10,14,8,15,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177350 : Forces 14 118 16 [1,3,9,0,11,10,14,8,0,6,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step167567 : Forces 14 118 15 [1,3,9,0,11,10,14,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177349⟩, True.intro⟩, step177350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177351 : Forces 14 118 16 [1,3,9,0,11,10,0,8,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177352 : Forces 14 118 16 [1,3,9,15,11,10,0,8,14,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step183078 : Forces 14 118 17 [1,3,9,0,11,10,15,8,14,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183079 : Forces 14 118 17 [1,3,9,16,11,10,15,8,14,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step183080 : Forces 14 118 17 [1,3,9,0,11,10,15,8,14,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177353 : Forces 14 118 16 [1,3,9,0,11,10,15,8,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step183078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177354 : Forces 14 118 16 [1,3,9,0,11,10,0,8,14,6,15,5,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step167568 : Forces 14 118 15 [1,3,9,0,11,10,0,8,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step177351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177352⟩, True.intro⟩, True.intro⟩, step177353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167569 : Forces 14 118 15 [1,3,9,0,11,10,0,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step149255 : Forces 14 118 14 [1,3,9,0,11,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167566⟩, True.intro⟩, True.intro⟩, step167567⟩, True.intro⟩, step167568⟩, True.intro⟩, step167569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110502 : Forces 14 118 13 [1,3,9,0,11,10,0,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step149255
  decide +kernel

theorem step63572 : Forces 14 118 12 [1,3,9,0,11,10,0,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step110502
  decide +kernel

theorem step63573 : Forces 14 118 12 [1,3,9,0,0,10,11,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58841842082102),(1666,p 0x2529162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step63574 : Forces 14 118 12 [1,3,9,0,0,10,0,8,11,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step63575 : Forces 14 118 12 [1,3,9,0,0,10,0,8,0,6,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step33215 : Forces 14 118 11 [1,3,9,0,0,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63571⟩, step63572⟩, True.intro⟩, step63573⟩, True.intro⟩, step63574⟩, True.intro⟩, step63575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33216 : Forces 14 118 11 [1,3,9,0,0,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c89e58841842082102),(1666,p 0x94a46962108)] ?_
  decide +kernel

theorem step33217 : Forces 14 118 11 [1,3,9,0,0,0,0,8,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1e6962108)] ?_
  decide +kernel

theorem step33218 : Forces 14 118 11 [1,3,9,0,0,0,0,8,0,6,10,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xa9294113cd14a40841842082102),(5000,p 0x94a479a294a)] ?_
  decide +kernel

theorem step17625 : Forces 14 118 10 [1,3,9,0,0,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33213⟩, step33214⟩, step33215⟩, step33216⟩, True.intro⟩, step33217⟩, True.intro⟩, step33218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33219 : Forces 14 118 11 [1,3,0,9,0,0,0,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step33220 : Forces 14 118 11 [1,3,10,9,0,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x6cd5a8b94941544f18a40a51852882942),(322,p 0x6cd5a8a94941344d18a40a51852882942),(968,p 0xd9ab51529282289a2948),(2258,p 0x94a479a294a)] ?_
  decide +kernel

theorem step63576 : Forces 14 118 12 [1,3,0,9,10,0,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step63577 : Forces 14 118 12 [1,3,11,9,10,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step110503 : Forces 14 118 13 [1,3,0,9,10,11,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step110504 : Forces 14 118 13 [1,3,12,9,10,11,0,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step149256 : Forces 14 118 14 [1,3,0,9,10,11,12,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149257 : Forces 14 118 14 [1,3,13,9,10,11,12,8,0,6,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d96940a49c524c),(909,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149258 : Forces 14 118 14 [1,3,0,9,10,11,12,8,13,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step149259 : Forces 14 118 14 [1,3,0,9,10,11,12,8,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110505 : Forces 14 118 13 [1,3,0,9,10,11,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149258⟩, True.intro⟩, step149259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110506 : Forces 14 118 13 [1,3,0,9,10,11,0,8,12,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step110507 : Forces 14 118 13 [1,3,0,9,10,11,0,8,0,6,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step63578 : Forces 14 118 12 [1,3,0,9,10,11,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110505⟩, True.intro⟩, step110506⟩, True.intro⟩, step110507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63579 : Forces 14 118 12 [1,3,0,9,10,0,11,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step63580 : Forces 14 118 12 [1,3,0,9,10,0,0,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step63581 : Forces 14 118 12 [1,3,0,9,10,0,0,8,0,6,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0xd96941544831439882c518828c2),(666,p 0xb949411447314318824418820c2),(667,p 0x1e318c)] ?_
  decide +kernel

theorem step33221 : Forces 14 118 11 [1,3,0,9,10,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63577⟩, True.intro⟩, True.intro⟩, step63578⟩, step63579⟩, True.intro⟩, step63580⟩, True.intro⟩, step63581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63582 : Forces 14 118 12 [1,3,0,9,0,10,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step63583 : Forces 14 118 12 [1,3,11,9,0,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step110508 : Forces 14 118 13 [1,3,0,9,11,10,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step110509 : Forces 14 118 13 [1,3,12,9,11,10,0,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step110510 : Forces 14 118 13 [1,3,0,9,11,10,12,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step110511 : Forces 14 118 13 [1,3,0,9,11,10,0,8,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step149260 : Forces 14 118 14 [1,3,0,9,11,10,0,8,0,6,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step149261 : Forces 14 118 14 [1,3,13,9,11,10,0,8,0,6,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step149262 : Forces 14 118 14 [1,3,0,9,11,10,13,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step149263 : Forces 14 118 14 [1,3,0,9,11,10,0,8,13,6,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step110512 : Forces 14 118 13 [1,3,0,9,11,10,0,8,0,6,12,5,2] [] Required := by
  refine splitGap ?_ step149260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149262⟩, True.intro⟩, step149263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63584 : Forces 14 118 12 [1,3,0,9,11,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110510⟩, True.intro⟩, step110511⟩, True.intro⟩, step110512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110513 : Forces 14 118 13 [1,3,0,9,0,10,11,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110514 : Forces 14 118 13 [1,3,12,9,0,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step110515 : Forces 14 118 13 [1,3,0,9,12,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step149264 : Forces 14 118 14 [1,3,0,9,0,10,11,8,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149265 : Forces 14 118 14 [1,3,13,9,0,10,11,8,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step167570 : Forces 14 118 15 [1,3,0,9,13,10,11,8,12,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167571 : Forces 14 118 15 [1,3,14,9,13,10,11,8,12,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step167572 : Forces 14 118 15 [1,3,0,9,13,10,11,8,12,6,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step149266 : Forces 14 118 14 [1,3,0,9,13,10,11,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step167570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149267 : Forces 14 118 14 [1,3,0,9,0,10,11,8,12,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110516 : Forces 14 118 13 [1,3,0,9,0,10,11,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149265⟩, True.intro⟩, step149266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110517 : Forces 14 118 13 [1,3,0,9,0,10,11,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63585 : Forces 14 118 12 [1,3,0,9,0,10,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110514⟩, True.intro⟩, step110515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110516⟩, True.intro⟩, step110517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110518 : Forces 14 118 13 [1,3,0,9,0,10,0,8,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110519 : Forces 14 118 13 [1,3,12,9,0,10,0,8,11,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step110520 : Forces 14 118 13 [1,3,0,9,12,10,0,8,11,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step149268 : Forces 14 118 14 [1,3,0,9,0,10,12,8,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149269 : Forces 14 118 14 [1,3,13,9,0,10,12,8,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step149270 : Forces 14 118 14 [1,3,0,9,13,10,12,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step149271 : Forces 14 118 14 [1,3,0,9,0,10,12,8,11,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110521 : Forces 14 118 13 [1,3,0,9,0,10,12,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149269⟩, True.intro⟩, step149270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110522 : Forces 14 118 13 [1,3,0,9,0,10,0,8,11,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63586 : Forces 14 118 12 [1,3,0,9,0,10,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110519⟩, True.intro⟩, step110520⟩, True.intro⟩, step110521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63587 : Forces 14 118 12 [1,3,0,9,0,10,0,8,0,6,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step33222 : Forces 14 118 11 [1,3,0,9,0,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63583⟩, True.intro⟩, step63584⟩, True.intro⟩, step63585⟩, True.intro⟩, step63586⟩, True.intro⟩, step63587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63588 : Forces 14 118 12 [1,3,0,9,0,0,10,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step63589 : Forces 14 118 12 [1,3,11,9,0,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1053,p 0x366ad45ca4a0524e44f18a40a51852882942),(526,p 0x6cc5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step110523 : Forces 14 118 13 [1,3,0,9,11,0,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step110524 : Forces 14 118 13 [1,3,12,9,11,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step149272 : Forces 14 118 14 [1,3,0,9,11,12,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149273 : Forces 14 118 14 [1,3,13,9,11,12,10,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step167573 : Forces 14 118 15 [1,3,0,9,11,12,10,8,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167574 : Forces 14 118 15 [1,3,14,9,11,12,10,8,13,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step167575 : Forces 14 118 15 [1,3,0,9,11,12,10,8,13,6,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step149274 : Forces 14 118 14 [1,3,0,9,11,12,10,8,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149275 : Forces 14 118 14 [1,3,0,9,11,12,10,8,0,6,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step110525 : Forces 14 118 13 [1,3,0,9,11,12,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149274⟩, True.intro⟩, step149275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110526 : Forces 14 118 13 [1,3,0,9,11,0,10,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110527 : Forces 14 118 13 [1,3,0,9,11,0,10,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63590 : Forces 14 118 12 [1,3,0,9,11,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110524⟩, True.intro⟩, True.intro⟩, step110525⟩, True.intro⟩, True.intro⟩, step110526⟩, True.intro⟩, step110527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110528 : Forces 14 118 13 [1,3,0,9,0,11,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step110529 : Forces 14 118 13 [1,3,12,9,0,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step110530 : Forces 14 118 13 [1,3,0,9,12,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step110531 : Forces 14 118 13 [1,3,0,9,0,11,10,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110532 : Forces 14 118 13 [1,3,0,9,0,11,10,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63591 : Forces 14 118 12 [1,3,0,9,0,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110529⟩, True.intro⟩, step110530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110531⟩, True.intro⟩, step110532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110533 : Forces 14 118 13 [1,3,0,9,0,0,10,8,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step110534 : Forces 14 118 13 [1,3,12,9,0,0,10,8,11,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step149276 : Forces 14 118 14 [1,3,0,9,12,0,10,8,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step149277 : Forces 14 118 14 [1,3,13,9,12,0,10,8,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step149278 : Forces 14 118 14 [1,3,0,9,12,13,10,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step149279 : Forces 14 118 14 [1,3,0,9,12,0,10,8,11,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110535 : Forces 14 118 13 [1,3,0,9,12,0,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149277⟩, True.intro⟩, True.intro⟩, step149278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149280 : Forces 14 118 14 [1,3,0,9,0,12,10,8,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149281 : Forces 14 118 14 [1,3,13,9,0,12,10,8,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step149282 : Forces 14 118 14 [1,3,0,9,13,12,10,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step149283 : Forces 14 118 14 [1,3,0,9,0,12,10,8,11,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110536 : Forces 14 118 13 [1,3,0,9,0,12,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149281⟩, True.intro⟩, step149282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110537 : Forces 14 118 13 [1,3,0,9,0,0,10,8,11,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63592 : Forces 14 118 12 [1,3,0,9,0,0,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110534⟩, True.intro⟩, step110535⟩, step110536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63593 : Forces 14 118 12 [1,3,0,9,0,0,10,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step33223 : Forces 14 118 11 [1,3,0,9,0,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63589⟩, True.intro⟩, step63590⟩, step63591⟩, True.intro⟩, True.intro⟩, step63592⟩, True.intro⟩, step63593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63594 : Forces 14 118 12 [1,3,0,9,0,0,0,8,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step63595 : Forces 14 118 12 [1,3,11,9,0,0,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 24 ?_
  decide +kernel

theorem step63596 : Forces 14 118 12 [1,3,0,9,11,0,0,8,10,6,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step110538 : Forces 14 118 13 [1,3,0,9,0,11,0,8,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110539 : Forces 14 118 13 [1,3,12,9,0,11,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110540 : Forces 14 118 13 [1,3,0,9,12,11,0,8,10,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step149284 : Forces 14 118 14 [1,3,0,9,0,11,12,8,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149285 : Forces 14 118 14 [1,3,13,9,0,11,12,8,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step149286 : Forces 14 118 14 [1,3,0,9,13,11,12,8,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 10 24 ?_
  decide +kernel

theorem step149287 : Forces 14 118 14 [1,3,0,9,0,11,12,8,10,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110541 : Forces 14 118 13 [1,3,0,9,0,11,12,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149285⟩, True.intro⟩, step149286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110542 : Forces 14 118 13 [1,3,0,9,0,11,0,8,10,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step63597 : Forces 14 118 12 [1,3,0,9,0,11,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110539⟩, True.intro⟩, step110540⟩, True.intro⟩, step110541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110543 : Forces 14 118 13 [1,3,0,9,0,0,11,8,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step110544 : Forces 14 118 13 [1,3,12,9,0,0,11,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110545 : Forces 14 118 13 [1,3,0,9,12,0,11,8,10,6,0,5,2] [] Required := by
  refine priced 5001 [(95,p 0xd9ab50d5a46ad0549314418834618830c2),(286,p 0xd9ab50d5a45ad04c831439882c518828c2),(143,p 0x6cd5a85ad24c731431882c518828c2)] ?_
  decide +kernel

theorem step149288 : Forces 14 118 14 [1,3,0,9,0,12,11,8,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149289 : Forces 14 118 14 [1,3,13,9,0,12,11,8,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step149290 : Forces 14 118 14 [1,3,0,9,13,12,11,8,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step149291 : Forces 14 118 14 [1,3,0,9,0,12,11,8,10,6,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step110546 : Forces 14 118 13 [1,3,0,9,0,12,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149289⟩, True.intro⟩, step149290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110547 : Forces 14 118 13 [1,3,0,9,0,0,11,8,10,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63598 : Forces 14 118 12 [1,3,0,9,0,0,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110544⟩, True.intro⟩, step110545⟩, step110546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63599 : Forces 14 118 12 [1,3,0,9,0,0,0,8,10,6,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step33224 : Forces 14 118 11 [1,3,0,9,0,0,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63595⟩, True.intro⟩, step63596⟩, step63597⟩, step63598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33225 : Forces 14 118 11 [1,3,0,9,0,0,0,8,0,6,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0x1b2d282a8a239482c518828c2),(238,p 0x1929282689e314824418820c2),(715,p 0x1729282289e314824418820c2),(476,p 0x79a294a)] ?_
  decide +kernel

theorem step17626 : Forces 14 118 10 [1,3,0,9,0,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33220⟩, True.intro⟩, step33221⟩, step33222⟩, step33223⟩, True.intro⟩, step33224⟩, True.intro⟩, step33225⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
