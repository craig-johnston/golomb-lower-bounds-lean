import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9661 : Forces 14 118 9 [1,4,0,0,6,0,0,3,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step35406 : Forces 14 118 11 [1,4,8,0,6,0,0,3,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step35407 : Forces 14 118 11 [1,4,8,10,6,0,0,3,0,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step35408 : Forces 14 118 11 [1,4,8,0,6,10,0,3,0,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6db5ca4a0990730839468a41852082902),(1,p 0x5d54c94a041ce),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step35409 : Forces 14 118 11 [1,4,8,0,6,0,10,3,0,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35410 : Forces 14 118 11 [1,4,8,0,6,0,0,3,10,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step67307 : Forces 14 118 12 [1,4,8,0,6,0,0,3,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step67308 : Forces 14 118 12 [1,4,8,11,6,0,0,3,0,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step168404 : Forces 14 118 15 [1,4,8,0,6,11,0,3,0,10,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168405 : Forces 14 118 15 [1,4,8,14,6,11,0,3,0,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step168406 : Forces 14 118 15 [1,4,8,0,6,11,14,3,0,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step168407 : Forces 14 118 15 [1,4,8,0,6,11,0,3,14,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step177746 : Forces 14 118 16 [1,4,8,0,6,11,0,3,0,10,14,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step177747 : Forces 14 118 16 [1,4,8,15,6,11,0,3,0,10,14,7,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step177748 : Forces 14 118 16 [1,4,8,0,6,11,15,3,0,10,14,7,2] [] Required := by
  refine priced 9998 [(833,p 0xb94940949c68a41852082902),(2500,p 0x4c94a02108)] ?_
  decide +kernel

theorem step183365 : Forces 14 118 17 [1,4,8,0,6,11,0,3,15,10,14,7,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step183366 : Forces 14 118 17 [1,4,8,16,6,11,0,3,15,10,14,7,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step183367 : Forces 14 118 17 [1,4,8,0,6,11,16,3,15,10,14,7,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step177749 : Forces 14 118 16 [1,4,8,0,6,11,0,3,15,10,14,7,2] [] Required := by
  refine splitGap ?_ step183365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183366⟩, True.intro⟩, True.intro⟩, step183367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168408 : Forces 14 118 15 [1,4,8,0,6,11,0,3,0,10,14,7,2] [] Required := by
  refine splitGap ?_ step177746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177747⟩, True.intro⟩, True.intro⟩, step177748⟩, True.intro⟩, step177749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150775 : Forces 14 118 14 [1,4,8,0,6,11,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step168404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168405⟩, True.intro⟩, True.intro⟩, step168406⟩, True.intro⟩, step168407⟩, True.intro⟩, step168408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113817 : Forces 14 118 13 [1,4,8,0,6,11,0,3,0,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step150775
  decide +kernel

theorem step67309 : Forces 14 118 12 [1,4,8,0,6,11,0,3,0,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step113817
  decide +kernel

theorem step67310 : Forces 14 118 12 [1,4,8,0,6,0,11,3,0,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45cb4a0524e4c831468a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step67311 : Forces 14 118 12 [1,4,8,0,6,0,0,3,11,10,0,7,2] [] Required := by
  refine priced 50 [(1,p 0x366ad435691ab41554931468c41862083102),(1,p 0x366ad4356918b41554931468c41852082902),(1,p 0x366ad4356918b4154c931468c41852082902),(2,p 0x366ad42d6916b41344831468a41852082902),(2,p 0x22318c)] ?_
  decide +kernel

theorem step67312 : Forces 14 118 12 [1,4,8,0,6,0,0,3,0,10,11,7,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step35411 : Forces 14 118 11 [1,4,8,0,6,0,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step67307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67308⟩, True.intro⟩, step67309⟩, step67310⟩, True.intro⟩, step67311⟩, True.intro⟩, step67312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35412 : Forces 14 118 11 [1,4,8,0,6,0,0,3,0,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0xba64a5044d18c5162106),(1,p 0x2a99294113463142108)] ?_
  decide +kernel

theorem step18756 : Forces 14 118 10 [1,4,8,0,6,0,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step35406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35407⟩, True.intro⟩, step35408⟩, step35409⟩, True.intro⟩, step35410⟩, step35411⟩, step35412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9662 : Forces 14 118 9 [1,4,8,0,6,0,0,3,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18756
  decide +kernel

theorem step9663 : Forces 14 118 9 [1,4,0,8,6,0,0,3,0,0,0,7,2] [] Required := by
  refine priced 9999 [(169,p 0xdb6d9a94174c9314498834618830c2),(170,p 0xdb6d9694154c8314418834518828c2),(169,p 0xdb6d9694154c8314398834518828c2),(170,p 0xdb6b9694154c831439882c518828c2),(339,p 0xdb6b94941344831431882c518828c2),(678,p 0x5ad6)] ?_
  decide +kernel

theorem step35413 : Forces 14 118 11 [1,4,0,0,6,8,0,3,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step35414 : Forces 14 118 11 [1,4,10,0,6,8,0,3,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step35415 : Forces 14 118 11 [1,4,0,10,6,8,0,3,0,0,0,7,2] [] Required := by
  refine priced 10003 [(208,p 0x6db6cd4a0a94730939449c834618830c2),(521,p 0x6db6cb4a0992730839441c834618830c2),(209,p 0x6db5ca4a0992730839439c824418820c2)] ?_
  decide +kernel

theorem step35416 : Forces 14 118 11 [1,4,0,0,6,8,10,3,0,0,0,7,2] [] Required := by
  refine priced 9997 [(150,p 0x6db6cd4a06a4e2d2614929344818840c2),(301,p 0x36daa5250252712930d24418820c2),(677,p 0x1b6d5292812938d24418820c2),(301,p 0x1b5d5292812938b24318818c2),(75,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step35417 : Forces 14 118 11 [1,4,0,0,6,8,0,3,10,0,0,7,2] [] Required := by
  refine priced 9997 [(60,p 0x6db35491aa41528e612729334618830c2),(119,p 0x6db35491aa41528e612729134618830c2),(416,p 0x6db35491aa41528e612728f34618830c2),(119,p 0x6db354916a41324e612728f34618830c2),(476,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step67313 : Forces 14 118 12 [1,4,0,0,6,8,0,3,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113818 : Forces 14 118 13 [1,4,11,0,6,8,0,3,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113819 : Forces 14 118 13 [1,4,11,12,6,8,0,3,0,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step113820 : Forces 14 118 13 [1,4,11,0,6,8,12,3,0,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step113821 : Forces 14 118 13 [1,4,11,0,6,8,0,3,12,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step150776 : Forces 14 118 14 [1,4,11,0,6,8,0,3,0,10,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150777 : Forces 14 118 14 [1,4,11,13,6,8,0,3,0,10,12,7,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step150778 : Forces 14 118 14 [1,4,11,0,6,8,13,3,0,10,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step150779 : Forces 14 118 14 [1,4,11,0,6,8,0,3,13,10,12,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step113822 : Forces 14 118 13 [1,4,11,0,6,8,0,3,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step150776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150777⟩, True.intro⟩, True.intro⟩, step150778⟩, True.intro⟩, step150779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67314 : Forces 14 118 12 [1,4,11,0,6,8,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step113818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113819⟩, True.intro⟩, True.intro⟩, step113820⟩, True.intro⟩, step113821⟩, True.intro⟩, step113822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67315 : Forces 14 118 12 [1,4,0,11,6,8,0,3,0,10,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x366ad46cd4a0a94730939441c834618830c2),(371,p 0x366ad464b4a0a92730839441c834618830c2),(123,p 0x366ad45ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step67316 : Forces 14 118 12 [1,4,0,0,6,8,11,3,0,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step67317 : Forces 14 118 12 [1,4,0,0,6,8,0,3,11,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step113823 : Forces 14 118 13 [1,4,0,0,6,8,0,3,0,10,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step150780 : Forces 14 118 14 [1,4,12,0,6,8,0,3,0,10,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150781 : Forces 14 118 14 [1,4,12,13,6,8,0,3,0,10,11,7,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step150782 : Forces 14 118 14 [1,4,12,0,6,8,13,3,0,10,11,7,2] [] Required := by
  refine collision 4 8 9 13 30 ?_
  decide +kernel

theorem step150783 : Forces 14 118 14 [1,4,12,0,6,8,0,3,13,10,11,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step113824 : Forces 14 118 13 [1,4,12,0,6,8,0,3,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step150780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150781⟩, True.intro⟩, True.intro⟩, step150782⟩, True.intro⟩, step150783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113825 : Forces 14 118 13 [1,4,0,12,6,8,0,3,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step113826 : Forces 14 118 13 [1,4,0,0,6,8,12,3,0,10,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step113827 : Forces 14 118 13 [1,4,0,0,6,8,0,3,12,10,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step67318 : Forces 14 118 12 [1,4,0,0,6,8,0,3,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step113823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113824⟩, step113825⟩, True.intro⟩, True.intro⟩, step113826⟩, True.intro⟩, step113827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35418 : Forces 14 118 11 [1,4,0,0,6,8,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step67313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67314⟩, step67315⟩, True.intro⟩, True.intro⟩, step67316⟩, True.intro⟩, step67317⟩, True.intro⟩, step67318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67319 : Forces 14 118 12 [1,4,0,0,6,8,0,3,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67320 : Forces 14 118 12 [1,4,11,0,6,8,0,3,0,0,10,7,2] [] Required := by
  refine priced 9998 [(357,p 0x1b6cd4a0a92730939488c41862083102),(357,p 0x1b5ca4a0990730839468a41852082902),(357,p 0xba64a504473982908),(1072,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step67321 : Forces 14 118 12 [1,4,0,11,6,8,0,3,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step67322 : Forces 14 118 12 [1,4,0,0,6,8,11,3,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step67323 : Forces 14 118 12 [1,4,0,0,6,8,0,3,11,0,10,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step113828 : Forces 14 118 13 [1,4,0,0,6,8,0,3,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113829 : Forces 14 118 13 [1,4,12,0,6,8,0,3,0,11,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step113830 : Forces 14 118 13 [1,4,0,12,6,8,0,3,0,11,10,7,2] [] Required := by
  refine priced 10001 [(478,p 0x6cd4a0a92730939441c834618830c2),(192,p 0x6cb4a0992730839439c834618830c2),(239,p 0x2a4a5044839839ca24318818c2),(335,p 0x1325282241cc1c318818c2)] ?_
  decide +kernel

theorem step113831 : Forces 14 118 13 [1,4,0,0,6,8,12,3,0,11,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x15292812938d24418820c2),(1,p 0x15252812938b1c318818c2)] ?_
  decide +kernel

theorem step113832 : Forces 14 118 13 [1,4,0,0,6,8,0,3,12,11,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step67324 : Forces 14 118 12 [1,4,0,0,6,8,0,3,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step113828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113829⟩, step113830⟩, True.intro⟩, True.intro⟩, step113831⟩, True.intro⟩, step113832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35419 : Forces 14 118 11 [1,4,0,0,6,8,0,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step67319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67320⟩, step67321⟩, True.intro⟩, True.intro⟩, step67322⟩, True.intro⟩, step67323⟩, step67324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18757 : Forces 14 118 10 [1,4,0,0,6,8,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step35413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35414⟩, step35415⟩, True.intro⟩, True.intro⟩, step35416⟩, True.intro⟩, step35417⟩, step35418⟩, step35419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9664 : Forces 14 118 9 [1,4,0,0,6,8,0,3,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18757
  decide +kernel

theorem step35420 : Forces 14 118 11 [1,4,0,0,6,0,8,3,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step35421 : Forces 14 118 11 [1,4,10,0,6,0,8,3,0,0,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0x6db54a4a0524e4c831468a41852082902),(666,p 0x6db54a4a04a4e44831458a41842082102),(667,p 0x6554c94a0318c),(667,p 0xbaa4a52)] ?_
  decide +kernel

theorem step35422 : Forces 14 118 11 [1,4,0,10,6,0,8,3,0,0,0,7,2] [] Required := by
  refine priced 9997 [(357,p 0x6db6cb4a05a4e4c831441882c518828c2),(714,p 0x6db5ca4a0524e4c831439882c518828c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step35423 : Forces 14 118 11 [1,4,0,0,6,10,8,3,0,0,0,7,2] [] Required := by
  refine priced 9997 [(150,p 0x6db6cd4a06a4e2d2614929344818840c2),(301,p 0x36daa5250252712930d24418820c2),(677,p 0x1b6d5292812938d24418820c2),(301,p 0x1b5d5292812938b24318818c2),(75,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step35424 : Forces 14 118 11 [1,4,0,0,6,0,8,3,10,0,0,7,2] [] Required := by
  refine priced 10003 [(179,p 0x6db35491aa40b51ca92629134518828c2),(178,p 0x6db354916a40a51c992628f34518828c2),(357,p 0x6db2d4916a40a51c992628d2c518828c2),(179,p 0x6db2d4916a40a51c990628d2c518828c2),(536,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step113833 : Forces 14 118 13 [1,4,0,0,6,0,8,3,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113834 : Forces 14 118 13 [1,4,12,0,6,0,8,3,0,10,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step113835 : Forces 14 118 13 [1,4,0,12,6,0,8,3,0,10,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x366ad46cb4a0524e4c831439882c518828c2),(741,p 0x366ad45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step113836 : Forces 14 118 13 [1,4,0,0,6,12,8,3,0,10,0,7,2] [] Required := by
  refine priced 4999 [(52,p 0x366ad46cd4a05a4e292614929344818840c2),(21,p 0x366ad46cd4a05a4e292614929134518828c2),(543,p 0xd9ab515292812938d24418820c2),(198,p 0xd96b515292812938b1c318818c2)] ?_
  decide +kernel

theorem step113837 : Forces 14 118 13 [1,4,0,0,6,0,8,3,12,10,0,7,2] [] Required := by
  refine priced 10001 [(152,p 0x366ad4356916b40b59c992628f2c518828c2),(151,p 0x1b356a1ab48b5a0992628f2c518828c2),(152,p 0x1b356a1ab48b5a0990628f2c518828c2),(303,p 0xd9ab50b5a4990628d2c518828c2),(454,p 0xd9ab50b5a4990628b2c418820c2)] ?_
  decide +kernel

theorem step150784 : Forces 14 118 14 [1,4,0,0,6,0,8,3,0,10,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150785 : Forces 14 118 14 [1,4,13,0,6,0,8,3,0,10,12,7,2] [] Required := by
  refine priced 10002 [(476,p 0x5cb4a0524e4c831468a41852082902),(476,p 0x5ca4a0524e44831468a41852082902),(477,p 0x15292812939120c5162106)] ?_
  decide +kernel

theorem step150786 : Forces 14 118 14 [1,4,0,13,6,0,8,3,0,10,12,7,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step150787 : Forces 14 118 14 [1,4,0,0,6,13,8,3,0,10,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step150788 : Forces 14 118 14 [1,4,0,0,6,0,8,3,13,10,12,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step113838 : Forces 14 118 13 [1,4,0,0,6,0,8,3,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step150784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150785⟩, step150786⟩, True.intro⟩, step150787⟩, True.intro⟩, True.intro⟩, step150788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67325 : Forces 14 118 12 [1,4,0,0,6,0,8,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step113833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113834⟩, step113835⟩, True.intro⟩, step113836⟩, True.intro⟩, True.intro⟩, step113837⟩, True.intro⟩, step113838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35425 : Forces 14 118 11 [1,4,0,0,6,0,8,3,0,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step67325
  decide +kernel

theorem step113839 : Forces 14 118 13 [1,4,0,0,6,0,8,3,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113840 : Forces 14 118 13 [1,4,12,0,6,0,8,3,0,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step113841 : Forces 14 118 13 [1,4,0,12,6,0,8,3,0,0,10,7,2] [] Required := by
  refine priced 10003 [(351,p 0x1b64b4a0524e4c831441882c518828c2),(175,p 0x1b5cb4a0524e4c831441882c518828c2),(351,p 0x1b5cb4a0524e4c831439882c518828c2),(176,p 0x1b5cb4a0524e44831431882c518828c2),(175,p 0x55325281a318a1c318818c2)] ?_
  decide +kernel

theorem step113842 : Forces 14 118 13 [1,4,0,0,6,12,8,3,0,0,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x6d5292812938d24418820c2),(1,p 0x5d5252812938b1c318818c2)] ?_
  decide +kernel

theorem step113843 : Forces 14 118 13 [1,4,0,0,6,0,8,3,12,0,10,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c992629134518828c2),(1,p 0xa52878c628b1c318818c2),(1,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step150789 : Forces 14 118 14 [1,4,0,0,6,0,8,3,0,12,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150790 : Forces 14 118 14 [1,4,13,0,6,0,8,3,0,12,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150791 : Forces 14 118 14 [1,4,0,13,6,0,8,3,0,12,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step150792 : Forces 14 118 14 [1,4,0,0,6,13,8,3,0,12,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step150793 : Forces 14 118 14 [1,4,0,0,6,0,8,3,13,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step113844 : Forces 14 118 13 [1,4,0,0,6,0,8,3,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step150789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150790⟩, step150791⟩, True.intro⟩, step150792⟩, True.intro⟩, True.intro⟩, step150793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67326 : Forces 14 118 12 [1,4,0,0,6,0,8,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step113839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113840⟩, step113841⟩, True.intro⟩, step113842⟩, True.intro⟩, True.intro⟩, step113843⟩, step113844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35426 : Forces 14 118 11 [1,4,0,0,6,0,8,3,0,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step67326
  decide +kernel

theorem step18758 : Forces 14 118 10 [1,4,0,0,6,0,8,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step35420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35421⟩, step35422⟩, True.intro⟩, step35423⟩, True.intro⟩, True.intro⟩, step35424⟩, step35425⟩, step35426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9665 : Forces 14 118 9 [1,4,0,0,6,0,8,3,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18758
  decide +kernel

theorem step9666 : Forces 14 118 9 [1,4,0,0,6,0,0,3,8,0,0,7,2] [] Required := by
  refine priced 10002 [(370,p 0xdb66a9235482a992629134618830c2),(371,p 0xdb66a9231482a992628f2c518828c2),(370,p 0x1b294a2268c628b1c318818c2),(370,p 0x5ca52888c63091c318818c2)] ?_
  decide +kernel

theorem step35427 : Forces 14 118 11 [1,4,0,0,6,0,0,3,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step67327 : Forces 14 118 12 [1,4,10,0,6,0,0,3,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step67328 : Forces 14 118 12 [1,4,10,11,6,0,0,3,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step113845 : Forces 14 118 13 [1,4,10,0,6,11,0,3,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113846 : Forces 14 118 13 [1,4,10,12,6,11,0,3,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step113847 : Forces 14 118 13 [1,4,10,0,6,11,12,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step113848 : Forces 14 118 13 [1,4,10,0,6,11,0,3,12,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step150794 : Forces 14 118 14 [1,4,10,0,6,11,0,3,0,8,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150795 : Forces 14 118 14 [1,4,10,13,6,11,0,3,0,8,12,7,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step150796 : Forces 14 118 14 [1,4,10,0,6,11,13,3,0,8,12,7,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step150797 : Forces 14 118 14 [1,4,10,0,6,11,0,3,13,8,12,7,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step113849 : Forces 14 118 13 [1,4,10,0,6,11,0,3,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step150794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150795⟩, True.intro⟩, True.intro⟩, step150796⟩, True.intro⟩, step150797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67329 : Forces 14 118 12 [1,4,10,0,6,11,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step113845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113846⟩, True.intro⟩, True.intro⟩, step113847⟩, True.intro⟩, step113848⟩, True.intro⟩, step113849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67330 : Forces 14 118 12 [1,4,10,0,6,0,11,3,0,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67331 : Forces 14 118 12 [1,4,10,0,6,0,0,3,11,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step67332 : Forces 14 118 12 [1,4,10,0,6,0,0,3,0,8,11,7,2] [] Required := by
  refine priced 10 [(1,p 0xb96941544831468a41852082902),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step35428 : Forces 14 118 11 [1,4,10,0,6,0,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step67327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67328⟩, True.intro⟩, step67329⟩, step67330⟩, True.intro⟩, step67331⟩, True.intro⟩, step67332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35429 : Forces 14 118 11 [1,4,0,10,6,0,0,3,0,8,0,7,2] [] Required := by
  refine priced 4999 [(86,p 0x6cd5a8d9694154c8314418834518828c2),(259,p 0x6cd5a8d9694154c8314398834518828c2),(86,p 0x6cd5a8b96941544831439882c518828c2),(86,p 0x6cd5a8b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step67333 : Forces 14 118 12 [1,4,0,0,6,10,0,3,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67334 : Forces 14 118 12 [1,4,11,0,6,10,0,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step67335 : Forces 14 118 12 [1,4,0,11,6,10,0,3,0,8,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x366ad46cd4a0a94730939441c834618830c2),(371,p 0x366ad464b4a0a92730839441c834618830c2),(123,p 0x366ad45ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step67336 : Forces 14 118 12 [1,4,0,0,6,10,11,3,0,8,0,7,2] [] Required := by
  refine priced 9996 [(270,p 0x366ad46cd4a05a4e292614929134618830c2),(991,p 0xd9ab515292812938d24418820c2),(90,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step67337 : Forces 14 118 12 [1,4,0,0,6,10,0,3,11,8,0,7,2] [] Required := by
  refine priced 9995 [(312,p 0x366ad435691ab41528e612728f34518828c2),(313,p 0x366ad4356916b41524e610728f34518828c2),(312,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step113850 : Forces 14 118 13 [1,4,0,0,6,10,0,3,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113851 : Forces 14 118 13 [1,4,12,0,6,10,0,3,0,8,11,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step113852 : Forces 14 118 13 [1,4,0,12,6,10,0,3,0,8,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step113853 : Forces 14 118 13 [1,4,0,0,6,10,12,3,0,8,11,7,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step113854 : Forces 14 118 13 [1,4,0,0,6,10,0,3,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step67338 : Forces 14 118 12 [1,4,0,0,6,10,0,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step113850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113851⟩, step113852⟩, True.intro⟩, True.intro⟩, step113853⟩, True.intro⟩, step113854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35430 : Forces 14 118 11 [1,4,0,0,6,10,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step67333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67334⟩, step67335⟩, True.intro⟩, True.intro⟩, step67336⟩, True.intro⟩, step67337⟩, True.intro⟩, step67338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67339 : Forces 14 118 12 [1,4,0,0,6,0,10,3,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step67340 : Forces 14 118 12 [1,4,11,0,6,0,10,3,0,8,0,7,2] [] Required := by
  refine priced 10002 [(476,p 0x366ad45cb4a0524e4c831468a41852082902),(476,p 0x366ad45ca4a0524e44831468a41852082902),(477,p 0xd9ab515292812939120c5162106)] ?_
  decide +kernel

theorem step67341 : Forces 14 118 12 [1,4,0,11,6,0,10,3,0,8,0,7,2] [] Required := by
  refine priced 10001 [(654,p 0x366ad46cb4a0524e4c831441882c518828c2),(65,p 0x366ad45ca4a0524e44831439882c518828c2),(327,p 0x366ad454a4a0524e44831439882c518828c2),(65,p 0x1b356a2a5250292722398a2c518828c2)] ?_
  decide +kernel

theorem step67342 : Forces 14 118 12 [1,4,0,0,6,11,10,3,0,8,0,7,2] [] Required := by
  refine priced 9996 [(270,p 0x366ad46cd4a05a4e292614929134618830c2),(991,p 0xd9ab515292812938d24418820c2),(90,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step67343 : Forces 14 118 12 [1,4,0,0,6,0,10,3,11,8,0,7,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step113855 : Forces 14 118 13 [1,4,0,0,6,0,10,3,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113856 : Forces 14 118 13 [1,4,12,0,6,0,10,3,0,8,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e44831458a41842082102)] ?_
  decide +kernel

theorem step113857 : Forces 14 118 13 [1,4,0,12,6,0,10,3,0,8,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step113858 : Forces 14 118 13 [1,4,0,0,6,12,10,3,0,8,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step113859 : Forces 14 118 13 [1,4,0,0,6,0,10,3,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step67344 : Forces 14 118 12 [1,4,0,0,6,0,10,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step113855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113856⟩, step113857⟩, True.intro⟩, step113858⟩, True.intro⟩, True.intro⟩, step113859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35431 : Forces 14 118 11 [1,4,0,0,6,0,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step67339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67340⟩, step67341⟩, True.intro⟩, step67342⟩, True.intro⟩, True.intro⟩, step67343⟩, True.intro⟩, step67344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35432 : Forces 14 118 11 [1,4,0,0,6,0,0,3,10,8,0,7,2] [] Required := by
  refine priced 115 [(3,p 0x6cd5a86ad235682ea94629134618830c2),(2,p 0x6cd5a86ad235682e990628f34518828c2),(3,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step67345 : Forces 14 118 12 [1,4,0,0,6,0,0,3,0,8,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step67346 : Forces 14 118 12 [1,4,11,0,6,0,0,3,0,8,10,7,2] [] Required := by
  refine priced 10 [(1,p 0xb96941544831468a41852082902),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step67347 : Forces 14 118 12 [1,4,0,11,6,0,0,3,0,8,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step67348 : Forces 14 118 12 [1,4,0,0,6,11,0,3,0,8,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step113860 : Forces 14 118 13 [1,4,0,0,6,0,11,3,0,8,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113861 : Forces 14 118 13 [1,4,12,0,6,0,11,3,0,8,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step113862 : Forces 14 118 13 [1,4,0,12,6,0,11,3,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step113863 : Forces 14 118 13 [1,4,0,0,6,12,11,3,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step113864 : Forces 14 118 13 [1,4,0,0,6,0,11,3,12,8,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step67349 : Forces 14 118 12 [1,4,0,0,6,0,11,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step113860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113861⟩, step113862⟩, True.intro⟩, step113863⟩, True.intro⟩, True.intro⟩, step113864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67350 : Forces 14 118 12 [1,4,0,0,6,0,0,3,11,8,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step35433 : Forces 14 118 11 [1,4,0,0,6,0,0,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step67345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67346⟩, step67347⟩, True.intro⟩, step67348⟩, step67349⟩, True.intro⟩, step67350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18759 : Forces 14 118 10 [1,4,0,0,6,0,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step35427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35428⟩, step35429⟩, True.intro⟩, step35430⟩, step35431⟩, True.intro⟩, step35432⟩, True.intro⟩, step35433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9667 : Forces 14 118 9 [1,4,0,0,6,0,0,3,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18759
  decide +kernel

theorem step35434 : Forces 14 118 11 [1,4,0,0,6,0,0,3,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step35435 : Forces 14 118 11 [1,4,10,0,6,0,0,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step35436 : Forces 14 118 11 [1,4,0,10,6,0,0,3,0,0,8,7,2] [] Required := by
  refine priced 21 [(1,p 0x36d9a94174c9314418834618830c2),(1,p 0x36b94941344831431882c518828c2)] ?_
  decide +kernel

theorem step67351 : Forces 14 118 12 [1,4,0,0,6,10,0,3,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67352 : Forces 14 118 12 [1,4,11,0,6,10,0,3,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step67353 : Forces 14 118 12 [1,4,0,11,6,10,0,3,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step67354 : Forces 14 118 12 [1,4,0,0,6,10,11,3,0,0,8,7,2] [] Required := by
  refine priced 11 [(1,p 0x6d5292812938d24318818c2),(2,p 0x2e992940b1c318818c2),(1,p 0x55325281618c6)] ?_
  decide +kernel

theorem step67355 : Forces 14 118 12 [1,4,0,0,6,10,0,3,11,0,8,7,2] [] Required := by
  refine priced 9998 [(545,p 0x1b35491aa41524e612729134618830c2),(182,p 0x1b35491aa41524e612728d34518828c2),(546,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step113865 : Forces 14 118 13 [1,4,0,0,6,10,0,3,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113866 : Forces 14 118 13 [1,4,12,0,6,10,0,3,0,11,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113867 : Forces 14 118 13 [1,4,0,12,6,10,0,3,0,11,8,7,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step113868 : Forces 14 118 13 [1,4,0,0,6,10,12,3,0,11,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113869 : Forces 14 118 13 [1,4,0,0,6,10,0,3,12,11,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step67356 : Forces 14 118 12 [1,4,0,0,6,10,0,3,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step113865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113866⟩, step113867⟩, True.intro⟩, True.intro⟩, step113868⟩, True.intro⟩, step113869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35437 : Forces 14 118 11 [1,4,0,0,6,10,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step67351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67352⟩, step67353⟩, True.intro⟩, True.intro⟩, step67354⟩, True.intro⟩, step67355⟩, step67356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67357 : Forces 14 118 12 [1,4,0,0,6,0,10,3,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step67358 : Forces 14 118 12 [1,4,11,0,6,0,10,3,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step67359 : Forces 14 118 12 [1,4,0,11,6,0,10,3,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step67360 : Forces 14 118 12 [1,4,0,0,6,11,10,3,0,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step67361 : Forces 14 118 12 [1,4,0,0,6,0,10,3,11,0,8,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c992629134518828c2),(1,p 0xa52878c628b1c318818c2),(1,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step113870 : Forces 14 118 13 [1,4,0,0,6,0,10,3,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113871 : Forces 14 118 13 [1,4,12,0,6,0,10,3,0,11,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113872 : Forces 14 118 13 [1,4,0,12,6,0,10,3,0,11,8,7,2] [] Required := by
  refine priced 10002 [(417,p 0x6cc4a0524e4c831441882c518828c2),(208,p 0x5ca4a04a4e44831431882c518828c2),(625,p 0x5ca4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step113873 : Forces 14 118 13 [1,4,0,0,6,12,10,3,0,11,8,7,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step113874 : Forces 14 118 13 [1,4,0,0,6,0,10,3,12,11,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step67362 : Forces 14 118 12 [1,4,0,0,6,0,10,3,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step113870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113871⟩, step113872⟩, True.intro⟩, step113873⟩, True.intro⟩, True.intro⟩, step113874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35438 : Forces 14 118 11 [1,4,0,0,6,0,10,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step67357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67358⟩, step67359⟩, True.intro⟩, step67360⟩, True.intro⟩, True.intro⟩, step67361⟩, step67362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35439 : Forces 14 118 11 [1,4,0,0,6,0,0,3,10,0,8,7,2] [] Required := by
  refine priced 9998 [(163,p 0x366a9235482e992629334618830c2),(109,p 0x366a9235482e992628f34618830c2),(271,p 0x366a9235482e992628f34518828c2),(109,p 0x366a9235482a992628f34518828c2),(978,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step67363 : Forces 14 118 12 [1,4,0,0,6,0,0,3,0,10,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step67364 : Forces 14 118 12 [1,4,11,0,6,0,0,3,0,10,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step67365 : Forces 14 118 12 [1,4,0,11,6,0,0,3,0,10,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step67366 : Forces 14 118 12 [1,4,0,0,6,11,0,3,0,10,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step113875 : Forces 14 118 13 [1,4,0,0,6,0,11,3,0,10,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113876 : Forces 14 118 13 [1,4,12,0,6,0,11,3,0,10,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113877 : Forces 14 118 13 [1,4,0,12,6,0,11,3,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step113878 : Forces 14 118 13 [1,4,0,0,6,12,11,3,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step113879 : Forces 14 118 13 [1,4,0,0,6,0,11,3,12,10,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step67367 : Forces 14 118 12 [1,4,0,0,6,0,11,3,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step113875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113876⟩, step113877⟩, True.intro⟩, step113878⟩, True.intro⟩, True.intro⟩, step113879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67368 : Forces 14 118 12 [1,4,0,0,6,0,0,3,11,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step35440 : Forces 14 118 11 [1,4,0,0,6,0,0,3,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step67363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67364⟩, step67365⟩, True.intro⟩, step67366⟩, step67367⟩, True.intro⟩, step67368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18760 : Forces 14 118 10 [1,4,0,0,6,0,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step35434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35435⟩, step35436⟩, True.intro⟩, step35437⟩, step35438⟩, True.intro⟩, step35439⟩, step35440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9668 : Forces 14 118 9 [1,4,0,0,6,0,0,3,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step18760
  decide +kernel

theorem step4081 : Forces 14 118 8 [1,4,0,0,6,0,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step9661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9662⟩, step9663⟩, True.intro⟩, step9664⟩, step9665⟩, True.intro⟩, step9666⟩, step9667⟩, step9668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4082 : Forces 14 118 8 [1,4,0,0,0,6,0,3,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d282a49cc44f34518828c2),(2,p 0x6db6d529282641cc3cd24418820c2),(2,p 0x6db55325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

end Pure14L118
