import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21294 : Forces 14 118 10 [1,6,8,0,0,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a278c41852082902),(2,p 0x1b6d529282689e68841842082102),(2,p 0x1b55325282279a2108)] ?_
  decide +kernel

theorem step21295 : Forces 14 118 10 [1,6,8,9,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x36daa52504d13462902946),(3,p 0x36baa52504d13462902946),(3,p 0x36baa52504513462902946),(4,p 0x36baa52504512c52902946),(1,p 0x36ba64a5044d2c52902946)] ?_
  decide +kernel

theorem step39609 : Forces 14 118 11 [1,6,8,0,9,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step39610 : Forces 14 118 11 [1,6,8,10,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step75699 : Forces 14 118 12 [1,6,8,0,9,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step75700 : Forces 14 118 12 [1,6,8,11,9,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step75701 : Forces 14 118 12 [1,6,8,0,9,10,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75702 : Forces 14 118 12 [1,6,8,0,9,10,0,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step123360 : Forces 14 118 13 [1,6,8,0,9,10,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step123361 : Forces 14 118 13 [1,6,8,12,9,10,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step155914 : Forces 14 118 14 [1,6,8,0,9,10,12,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155915 : Forces 14 118 14 [1,6,8,13,9,10,12,4,0,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step186704 : Forces 14 118 19 [1,6,8,0,9,10,12,4,13,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186705 : Forces 14 118 19 [1,6,8,18,9,10,12,4,13,11,0,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step186706 : Forces 14 118 19 [1,6,8,0,9,10,12,4,13,11,18,3,2] [] Required := by
  refine collision 6 9 9 11 29 ?_
  decide +kernel

theorem step186147 : Forces 14 118 18 [1,6,8,0,9,10,12,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step186704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184294 : Forces 14 118 17 [1,6,8,0,9,10,12,4,13,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186147
  decide +kernel

theorem step179642 : Forces 14 118 16 [1,6,8,0,9,10,12,4,13,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184294
  decide +kernel

theorem step171405 : Forces 14 118 15 [1,6,8,0,9,10,12,4,13,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179642
  decide +kernel

theorem step155916 : Forces 14 118 14 [1,6,8,0,9,10,12,4,13,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171405
  decide +kernel

theorem step155917 : Forces 14 118 14 [1,6,8,0,9,10,12,4,0,11,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123362 : Forces 14 118 13 [1,6,8,0,9,10,12,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step155914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155916⟩, True.intro⟩, step155917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155918 : Forces 14 118 14 [1,6,8,0,9,10,0,4,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step155919 : Forces 14 118 14 [1,6,8,13,9,10,0,4,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step155920 : Forces 14 118 14 [1,6,8,0,9,10,13,4,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step155921 : Forces 14 118 14 [1,6,8,0,9,10,0,4,12,11,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step123363 : Forces 14 118 13 [1,6,8,0,9,10,0,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step155918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155919⟩, True.intro⟩, True.intro⟩, step155920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123364 : Forces 14 118 13 [1,6,8,0,9,10,0,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75703 : Forces 14 118 12 [1,6,8,0,9,10,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123361⟩, True.intro⟩, True.intro⟩, step123362⟩, True.intro⟩, step123363⟩, True.intro⟩, step123364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75704 : Forces 14 118 12 [1,6,8,0,9,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39611 : Forces 14 118 11 [1,6,8,0,9,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75700⟩, True.intro⟩, True.intro⟩, step75701⟩, True.intro⟩, step75702⟩, step75703⟩, step75704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39612 : Forces 14 118 11 [1,6,8,0,9,0,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step39613 : Forces 14 118 11 [1,6,8,0,9,0,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step75705 : Forces 14 118 12 [1,6,8,0,9,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step75706 : Forces 14 118 12 [1,6,8,11,9,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step123365 : Forces 14 118 13 [1,6,8,0,9,11,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step123366 : Forces 14 118 13 [1,6,8,12,9,11,0,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step155922 : Forces 14 118 14 [1,6,8,0,9,11,12,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155923 : Forces 14 118 14 [1,6,8,13,9,11,12,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step155924 : Forces 14 118 14 [1,6,8,0,9,11,12,4,13,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step155925 : Forces 14 118 14 [1,6,8,0,9,11,12,4,0,10,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123367 : Forces 14 118 13 [1,6,8,0,9,11,12,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step155922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155924⟩, True.intro⟩, step155925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155926 : Forces 14 118 14 [1,6,8,0,9,11,0,4,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step155927 : Forces 14 118 14 [1,6,8,13,9,11,0,4,12,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step186707 : Forces 14 118 19 [1,6,8,0,9,11,13,4,12,10,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186708 : Forces 14 118 19 [1,6,8,18,9,11,13,4,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step186709 : Forces 14 118 19 [1,6,8,0,9,11,13,4,12,10,18,3,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step186148 : Forces 14 118 18 [1,6,8,0,9,11,13,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step186707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184295 : Forces 14 118 17 [1,6,8,0,9,11,13,4,12,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186148
  decide +kernel

theorem step179643 : Forces 14 118 16 [1,6,8,0,9,11,13,4,12,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step184295
  decide +kernel

theorem step171406 : Forces 14 118 15 [1,6,8,0,9,11,13,4,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179643
  decide +kernel

theorem step155928 : Forces 14 118 14 [1,6,8,0,9,11,13,4,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171406
  decide +kernel

theorem step155929 : Forces 14 118 14 [1,6,8,0,9,11,0,4,12,10,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step123368 : Forces 14 118 13 [1,6,8,0,9,11,0,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step155926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155927⟩, True.intro⟩, True.intro⟩, step155928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123369 : Forces 14 118 13 [1,6,8,0,9,11,0,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75707 : Forces 14 118 12 [1,6,8,0,9,11,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123366⟩, True.intro⟩, True.intro⟩, step123367⟩, True.intro⟩, step123368⟩, True.intro⟩, step123369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75708 : Forces 14 118 12 [1,6,8,0,9,0,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75709 : Forces 14 118 12 [1,6,8,0,9,0,0,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step75710 : Forces 14 118 12 [1,6,8,0,9,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39614 : Forces 14 118 11 [1,6,8,0,9,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75706⟩, True.intro⟩, step75707⟩, step75708⟩, True.intro⟩, step75709⟩, True.intro⟩, step75710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39615 : Forces 14 118 11 [1,6,8,0,9,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21296 : Forces 14 118 10 [1,6,8,0,9,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39610⟩, True.intro⟩, step39611⟩, step39612⟩, True.intro⟩, step39613⟩, step39614⟩, step39615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39616 : Forces 14 118 11 [1,6,8,0,0,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step39617 : Forces 14 118 11 [1,6,8,10,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step75711 : Forces 14 118 12 [1,6,8,0,10,9,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step75712 : Forces 14 118 12 [1,6,8,11,10,9,0,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step75713 : Forces 14 118 12 [1,6,8,0,10,9,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75714 : Forces 14 118 12 [1,6,8,0,10,9,0,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step123370 : Forces 14 118 13 [1,6,8,0,10,9,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step123371 : Forces 14 118 13 [1,6,8,12,10,9,0,4,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step155930 : Forces 14 118 14 [1,6,8,0,10,9,12,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155931 : Forces 14 118 14 [1,6,8,13,10,9,12,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step186710 : Forces 14 118 19 [1,6,8,0,10,9,12,4,13,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186711 : Forces 14 118 19 [1,6,8,18,10,9,12,4,13,11,0,3,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step186712 : Forces 14 118 19 [1,6,8,0,10,9,12,4,13,11,18,3,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step186149 : Forces 14 118 18 [1,6,8,0,10,9,12,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step186710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184296 : Forces 14 118 17 [1,6,8,0,10,9,12,4,13,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186149
  decide +kernel

theorem step179644 : Forces 14 118 16 [1,6,8,0,10,9,12,4,13,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184296
  decide +kernel

theorem step171407 : Forces 14 118 15 [1,6,8,0,10,9,12,4,13,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179644
  decide +kernel

theorem step155932 : Forces 14 118 14 [1,6,8,0,10,9,12,4,13,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171407
  decide +kernel

theorem step155933 : Forces 14 118 14 [1,6,8,0,10,9,12,4,0,11,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123372 : Forces 14 118 13 [1,6,8,0,10,9,12,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step155930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155932⟩, True.intro⟩, step155933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155934 : Forces 14 118 14 [1,6,8,0,10,9,0,4,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step155935 : Forces 14 118 14 [1,6,8,13,10,9,0,4,12,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step186713 : Forces 14 118 19 [1,6,8,0,10,9,13,4,12,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186714 : Forces 14 118 19 [1,6,8,18,10,9,13,4,12,11,0,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step186715 : Forces 14 118 19 [1,6,8,0,10,9,13,4,12,11,18,3,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step186150 : Forces 14 118 18 [1,6,8,0,10,9,13,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step186713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184297 : Forces 14 118 17 [1,6,8,0,10,9,13,4,12,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186150
  decide +kernel

theorem step179645 : Forces 14 118 16 [1,6,8,0,10,9,13,4,12,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step184297
  decide +kernel

theorem step171408 : Forces 14 118 15 [1,6,8,0,10,9,13,4,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179645
  decide +kernel

theorem step155936 : Forces 14 118 14 [1,6,8,0,10,9,13,4,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171408
  decide +kernel

theorem step155937 : Forces 14 118 14 [1,6,8,0,10,9,0,4,12,11,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step123373 : Forces 14 118 13 [1,6,8,0,10,9,0,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step155934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155935⟩, True.intro⟩, True.intro⟩, step155936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123374 : Forces 14 118 13 [1,6,8,0,10,9,0,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75715 : Forces 14 118 12 [1,6,8,0,10,9,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123371⟩, True.intro⟩, True.intro⟩, step123372⟩, True.intro⟩, step123373⟩, True.intro⟩, step123374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75716 : Forces 14 118 12 [1,6,8,0,10,9,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39618 : Forces 14 118 11 [1,6,8,0,10,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75712⟩, True.intro⟩, True.intro⟩, step75713⟩, True.intro⟩, step75714⟩, step75715⟩, step75716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39619 : Forces 14 118 11 [1,6,8,0,0,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step39620 : Forces 14 118 11 [1,6,8,0,0,9,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step75717 : Forces 14 118 12 [1,6,8,0,0,9,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step75718 : Forces 14 118 12 [1,6,8,11,0,9,0,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad454a4a0a92731118a40c51852882942),(1389,p 0xd9ab51529282641cc3462902946),(277,p 0x992940839c294a)] ?_
  decide +kernel

theorem step123375 : Forces 14 118 13 [1,6,8,0,11,9,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step123376 : Forces 14 118 13 [1,6,8,12,11,9,0,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step155938 : Forces 14 118 14 [1,6,8,0,11,9,12,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155939 : Forces 14 118 14 [1,6,8,13,11,9,12,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step186716 : Forces 14 118 19 [1,6,8,0,11,9,12,4,13,10,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186717 : Forces 14 118 19 [1,6,8,18,11,9,12,4,13,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step186718 : Forces 14 118 19 [1,6,8,0,11,9,12,4,13,10,18,3,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step186151 : Forces 14 118 18 [1,6,8,0,11,9,12,4,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step186716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184298 : Forces 14 118 17 [1,6,8,0,11,9,12,4,13,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186151
  decide +kernel

theorem step179646 : Forces 14 118 16 [1,6,8,0,11,9,12,4,13,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184298
  decide +kernel

theorem step171409 : Forces 14 118 15 [1,6,8,0,11,9,12,4,13,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179646
  decide +kernel

theorem step155940 : Forces 14 118 14 [1,6,8,0,11,9,12,4,13,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171409
  decide +kernel

theorem step155941 : Forces 14 118 14 [1,6,8,0,11,9,12,4,0,10,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123377 : Forces 14 118 13 [1,6,8,0,11,9,12,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step155938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155940⟩, True.intro⟩, step155941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155942 : Forces 14 118 14 [1,6,8,0,11,9,0,4,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step186152 : Forces 14 118 18 [1,6,8,13,11,9,0,4,12,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step186153 : Forces 14 118 18 [1,6,8,13,11,9,17,4,12,10,0,3,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step186154 : Forces 14 118 18 [1,6,8,13,11,9,0,4,12,10,17,3,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step184299 : Forces 14 118 17 [1,6,8,13,11,9,0,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step186152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179647 : Forces 14 118 16 [1,6,8,13,11,9,0,4,12,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step184299
  decide +kernel

theorem step171410 : Forces 14 118 15 [1,6,8,13,11,9,0,4,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179647
  decide +kernel

theorem step155943 : Forces 14 118 14 [1,6,8,13,11,9,0,4,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171410
  decide +kernel

theorem step155944 : Forces 14 118 14 [1,6,8,0,11,9,13,4,12,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step155945 : Forces 14 118 14 [1,6,8,0,11,9,0,4,12,10,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step123378 : Forces 14 118 13 [1,6,8,0,11,9,0,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step155942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155943⟩, True.intro⟩, True.intro⟩, step155944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123379 : Forces 14 118 13 [1,6,8,0,11,9,0,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75719 : Forces 14 118 12 [1,6,8,0,11,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123376⟩, True.intro⟩, True.intro⟩, step123377⟩, True.intro⟩, step123378⟩, True.intro⟩, step123379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75720 : Forces 14 118 12 [1,6,8,0,0,9,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75721 : Forces 14 118 12 [1,6,8,0,0,9,0,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step75722 : Forces 14 118 12 [1,6,8,0,0,9,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39621 : Forces 14 118 11 [1,6,8,0,0,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75718⟩, step75719⟩, True.intro⟩, step75720⟩, True.intro⟩, step75721⟩, True.intro⟩, step75722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39622 : Forces 14 118 11 [1,6,8,0,0,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21297 : Forces 14 118 10 [1,6,8,0,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39617⟩, step39618⟩, True.intro⟩, step39619⟩, True.intro⟩, step39620⟩, step39621⟩, step39622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21298 : Forces 14 118 10 [1,6,8,0,0,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1429,p 0xdb6a94940949c8a258a41842082102),(1428,p 0x5d54c94a06962108)] ?_
  decide +kernel

theorem step39623 : Forces 14 118 11 [1,6,8,0,0,0,0,4,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a278c41852082902),(2,p 0xdb6529229482689e68841842082102),(2,p 0x1b294a2279a2108)] ?_
  decide +kernel

theorem step39624 : Forces 14 118 11 [1,6,8,10,0,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 10001 [(833,p 0xdae529229482689a2948),(834,p 0xdaa529229482689a2948),(833,p 0xdaa529229482269a2948),(1667,p 0x17294a1a294a)] ?_
  decide +kernel

theorem step75723 : Forces 14 118 12 [1,6,8,0,10,0,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step75724 : Forces 14 118 12 [1,6,8,11,10,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step123380 : Forces 14 118 13 [1,6,8,0,10,11,0,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step123381 : Forces 14 118 13 [1,6,8,12,10,11,0,4,9,0,0,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xdaa529229482639cc),(1666,p 0x6ca52841ce),(3334,p 0x5294)] ?_
  decide +kernel

theorem step123382 : Forces 14 118 13 [1,6,8,0,10,11,12,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6ca5282108),(6667,p 0xa5282108)] ?_
  decide +kernel

theorem step123383 : Forces 14 118 13 [1,6,8,0,10,11,0,4,9,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step123384 : Forces 14 118 13 [1,6,8,0,10,11,0,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75725 : Forces 14 118 12 [1,6,8,0,10,11,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123381⟩, True.intro⟩, True.intro⟩, step123382⟩, True.intro⟩, True.intro⟩, step123383⟩, step123384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75726 : Forces 14 118 12 [1,6,8,0,10,0,11,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75727 : Forces 14 118 12 [1,6,8,0,10,0,0,4,9,11,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468c41852082902),(869,p 0x3c63182108)] ?_
  decide +kernel

theorem step75728 : Forces 14 118 12 [1,6,8,0,10,0,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39625 : Forces 14 118 11 [1,6,8,0,10,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75724⟩, True.intro⟩, step75725⟩, step75726⟩, True.intro⟩, True.intro⟩, step75727⟩, step75728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75729 : Forces 14 118 12 [1,6,8,0,0,10,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step75730 : Forces 14 118 12 [1,6,8,11,0,10,0,4,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6d5294914a4111ce61a2948)] ?_
  decide +kernel

theorem step123385 : Forces 14 118 13 [1,6,8,0,11,10,0,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step123386 : Forces 14 118 13 [1,6,8,12,11,10,0,4,9,0,0,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xdaa529229482639cc),(1666,p 0x6ca52841ce),(3334,p 0x5294)] ?_
  decide +kernel

theorem step123387 : Forces 14 118 13 [1,6,8,0,11,10,12,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6ca5282108),(6667,p 0xa5282108)] ?_
  decide +kernel

theorem step123388 : Forces 14 118 13 [1,6,8,0,11,10,0,4,9,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step123389 : Forces 14 118 13 [1,6,8,0,11,10,0,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75731 : Forces 14 118 12 [1,6,8,0,11,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123386⟩, True.intro⟩, True.intro⟩, step123387⟩, True.intro⟩, True.intro⟩, step123388⟩, step123389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75732 : Forces 14 118 12 [1,6,8,0,0,10,11,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75733 : Forces 14 118 12 [1,6,8,0,0,10,0,4,9,11,0,3,2] [] Required := by
  refine priced 10001 [(769,p 0x366ad435691ab41524e62268c41852082902),(257,p 0x6ad64c83986922106),(1795,p 0x1ce7162108)] ?_
  decide +kernel

theorem step75734 : Forces 14 118 12 [1,6,8,0,0,10,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39626 : Forces 14 118 11 [1,6,8,0,0,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75730⟩, step75731⟩, True.intro⟩, step75732⟩, True.intro⟩, True.intro⟩, step75733⟩, step75734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39627 : Forces 14 118 11 [1,6,8,0,0,0,10,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step39628 : Forces 14 118 11 [1,6,8,0,0,0,0,4,9,10,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5a86ad235682a9a268c41852082902),(769,p 0x2d6b226962108),(1539,p 0x1e6962108)] ?_
  decide +kernel

theorem step39629 : Forces 14 118 11 [1,6,8,0,0,0,0,4,9,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21299 : Forces 14 118 10 [1,6,8,0,0,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39624⟩, step39625⟩, step39626⟩, step39627⟩, True.intro⟩, True.intro⟩, step39628⟩, step39629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39630 : Forces 14 118 11 [1,6,8,0,0,0,0,4,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step39631 : Forces 14 118 11 [1,6,8,10,0,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941544f18a40a51852882942),(834,p 0x1b356a2a52504d13452902946),(833,p 0x94a4318c)] ?_
  decide +kernel

theorem step75735 : Forces 14 118 12 [1,6,8,0,10,0,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step75736 : Forces 14 118 12 [1,6,8,11,10,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step123390 : Forces 14 118 13 [1,6,8,0,10,11,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step123391 : Forces 14 118 13 [1,6,8,12,10,11,0,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step155946 : Forces 14 118 14 [1,6,8,0,10,11,12,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155947 : Forces 14 118 14 [1,6,8,13,10,11,12,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step186719 : Forces 14 118 19 [1,6,8,0,10,11,12,4,13,9,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186720 : Forces 14 118 19 [1,6,8,18,10,11,12,4,13,9,0,3,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step186721 : Forces 14 118 19 [1,6,8,0,10,11,12,4,13,9,18,3,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step186155 : Forces 14 118 18 [1,6,8,0,10,11,12,4,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step186719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184300 : Forces 14 118 17 [1,6,8,0,10,11,12,4,13,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step186155
  decide +kernel

theorem step179648 : Forces 14 118 16 [1,6,8,0,10,11,12,4,13,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step184300
  decide +kernel

theorem step171411 : Forces 14 118 15 [1,6,8,0,10,11,12,4,13,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179648
  decide +kernel

theorem step155948 : Forces 14 118 14 [1,6,8,0,10,11,12,4,13,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step171411
  decide +kernel

theorem step155949 : Forces 14 118 14 [1,6,8,0,10,11,12,4,0,9,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123392 : Forces 14 118 13 [1,6,8,0,10,11,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155948⟩, True.intro⟩, step155949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123393 : Forces 14 118 13 [1,6,8,0,10,11,0,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step123394 : Forces 14 118 13 [1,6,8,0,10,11,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75737 : Forces 14 118 12 [1,6,8,0,10,11,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123391⟩, True.intro⟩, True.intro⟩, step123392⟩, True.intro⟩, step123393⟩, True.intro⟩, step123394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75738 : Forces 14 118 12 [1,6,8,0,10,0,11,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75739 : Forces 14 118 12 [1,6,8,0,10,0,0,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step75740 : Forces 14 118 12 [1,6,8,0,10,0,0,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39632 : Forces 14 118 11 [1,6,8,0,10,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step75735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75736⟩, True.intro⟩, step75737⟩, step75738⟩, True.intro⟩, step75739⟩, True.intro⟩, step75740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75741 : Forces 14 118 12 [1,6,8,0,0,10,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step75742 : Forces 14 118 12 [1,6,8,11,0,10,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad454a4a0a92731118a40c51852882942),(1389,p 0xd9ab51529282641cc3462902946),(277,p 0x992940839c294a)] ?_
  decide +kernel

theorem step123395 : Forces 14 118 13 [1,6,8,0,11,10,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step123396 : Forces 14 118 13 [1,6,8,12,11,10,0,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step155950 : Forces 14 118 14 [1,6,8,0,11,10,12,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155951 : Forces 14 118 14 [1,6,8,13,11,10,12,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step155952 : Forces 14 118 14 [1,6,8,0,11,10,12,4,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step155953 : Forces 14 118 14 [1,6,8,0,11,10,12,4,0,9,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123397 : Forces 14 118 13 [1,6,8,0,11,10,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155952⟩, True.intro⟩, step155953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123398 : Forces 14 118 13 [1,6,8,0,11,10,0,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step123399 : Forces 14 118 13 [1,6,8,0,11,10,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step75743 : Forces 14 118 12 [1,6,8,0,11,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123396⟩, True.intro⟩, True.intro⟩, step123397⟩, True.intro⟩, step123398⟩, True.intro⟩, step123399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75744 : Forces 14 118 12 [1,6,8,0,0,10,11,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step75745 : Forces 14 118 12 [1,6,8,0,0,10,0,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step75746 : Forces 14 118 12 [1,6,8,0,0,10,0,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step39633 : Forces 14 118 11 [1,6,8,0,0,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step75741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75742⟩, step75743⟩, True.intro⟩, step75744⟩, True.intro⟩, step75745⟩, True.intro⟩, step75746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39634 : Forces 14 118 11 [1,6,8,0,0,0,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step39635 : Forces 14 118 11 [1,6,8,0,0,0,0,4,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step39636 : Forces 14 118 11 [1,6,8,0,0,0,0,4,0,9,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21300 : Forces 14 118 10 [1,6,8,0,0,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39631⟩, step39632⟩, step39633⟩, step39634⟩, True.intro⟩, step39635⟩, True.intro⟩, step39636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21301 : Forces 14 118 10 [1,6,8,0,0,0,0,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step11412 : Forces 14 118 9 [1,6,8,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21295⟩, step21296⟩, step21297⟩, step21298⟩, True.intro⟩, step21299⟩, step21300⟩, step21301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21302 : Forces 14 118 10 [1,6,0,8,0,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step21303 : Forces 14 118 10 [1,6,9,8,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 5001 [(111,p 0xdb6a9494154d11ca40c51852882942),(667,p 0x36daa52504d13462902946),(111,p 0x36aaa4a504d13452902946),(111,p 0x94a4318c)] ?_
  decide +kernel

end Pure14L118
