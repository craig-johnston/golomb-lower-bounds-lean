import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35457 : Forces 14 118 11 [1,4,8,0,0,6,0,3,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step35458 : Forces 14 118 11 [1,4,8,10,0,6,0,3,0,0,0,7,2] [] Required := by
  refine priced 9999 [(270,p 0x6db6cd4a0a94731320a40c51862883142),(406,p 0xdb6a94941320e61a3148),(135,p 0xdb2a94941320e61a3148),(405,p 0xdb2a94941120e61a3148),(541,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step67388 : Forces 14 118 12 [1,4,8,0,10,6,0,3,0,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step67389 : Forces 14 118 12 [1,4,8,11,10,6,0,3,0,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step67390 : Forces 14 118 12 [1,4,8,0,10,6,11,3,0,0,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b6d7292814938949868a41852082902),(1,p 0xdb6a94940a49c58a41842082102),(1,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step67391 : Forces 14 118 12 [1,4,8,0,10,6,0,3,11,0,0,7,2] [] Required := by
  refine priced 40 [(3,p 0x36d96a48a520992730839468c41862083102),(4,p 0x2e52944483982108),(15,p 0x2e5294)] ?_
  decide +kernel

theorem step168414 : Forces 14 118 15 [1,4,8,0,10,6,0,3,0,11,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168415 : Forces 14 118 15 [1,4,8,14,10,6,0,3,0,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step168416 : Forces 14 118 15 [1,4,8,0,10,6,14,3,0,11,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c68841842082102),(1428,p 0x5ad64c94a02108)] ?_
  decide +kernel

theorem step168417 : Forces 14 118 15 [1,4,8,0,10,6,0,3,14,11,0,7,2] [] Required := by
  refine priced 10004 [(667,p 0x1b356a1ab48d5a0a94730939488c41862083102),(666,p 0x16b58839c2108)] ?_
  decide +kernel

theorem step177750 : Forces 14 118 16 [1,4,8,0,10,6,0,3,0,11,14,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step177751 : Forces 14 118 16 [1,4,8,15,10,6,0,3,0,11,14,7,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step177752 : Forces 14 118 16 [1,4,8,0,10,6,15,3,0,11,14,7,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step185733 : Forces 14 118 18 [1,4,8,0,10,6,0,3,15,11,14,7,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step185734 : Forces 14 118 18 [1,4,8,17,10,6,0,3,15,11,14,7,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step185735 : Forces 14 118 18 [1,4,8,0,10,6,17,3,15,11,14,7,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step183368 : Forces 14 118 17 [1,4,8,0,10,6,0,3,15,11,14,7,2] [] Required := by
  refine splitGap ?_ step185733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185734⟩, True.intro⟩, True.intro⟩, step185735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177753 : Forces 14 118 16 [1,4,8,0,10,6,0,3,15,11,14,7,2] [] Required := by
  refine advance 4 6 ?_ step183368
  decide +kernel

theorem step168418 : Forces 14 118 15 [1,4,8,0,10,6,0,3,0,11,14,7,2] [] Required := by
  refine splitGap ?_ step177750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177751⟩, True.intro⟩, True.intro⟩, step177752⟩, True.intro⟩, step177753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150809 : Forces 14 118 14 [1,4,8,0,10,6,0,3,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step168414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168415⟩, True.intro⟩, True.intro⟩, step168416⟩, True.intro⟩, step168417⟩, True.intro⟩, step168418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113892 : Forces 14 118 13 [1,4,8,0,10,6,0,3,0,11,0,7,2] [] Required := by
  refine advance 0 3 ?_ step150809
  decide +kernel

theorem step67392 : Forces 14 118 12 [1,4,8,0,10,6,0,3,0,11,0,7,2] [] Required := by
  refine advance 1 3 ?_ step113892
  decide +kernel

theorem step67393 : Forces 14 118 12 [1,4,8,0,10,6,0,3,0,0,11,7,2] [] Required := by
  refine priced 9998 [(714,p 0x1b5ca4a0990730839468c41852082902),(2143,p 0x2a992940839c2108),(714,p 0x2a992940739c2108),(2143,p 0x5294)] ?_
  decide +kernel

theorem step35459 : Forces 14 118 11 [1,4,8,0,10,6,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step67388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67389⟩, True.intro⟩, True.intro⟩, step67390⟩, True.intro⟩, step67391⟩, step67392⟩, step67393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35460 : Forces 14 118 11 [1,4,8,0,0,6,10,3,0,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35461 : Forces 14 118 11 [1,4,8,0,0,6,0,3,10,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step67394 : Forces 14 118 12 [1,4,8,0,0,6,0,3,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step67395 : Forces 14 118 12 [1,4,8,11,0,6,0,3,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51529282641cc3c62902946),(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step168419 : Forces 14 118 15 [1,4,8,0,11,6,0,3,0,10,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step168420 : Forces 14 118 15 [1,4,8,14,11,6,0,3,0,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step168421 : Forces 14 118 15 [1,4,8,0,11,6,14,3,0,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step168422 : Forces 14 118 15 [1,4,8,0,11,6,0,3,14,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step177754 : Forces 14 118 16 [1,4,8,0,11,6,0,3,0,10,14,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step177755 : Forces 14 118 16 [1,4,8,15,11,6,0,3,0,10,14,7,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step177756 : Forces 14 118 16 [1,4,8,0,11,6,15,3,0,10,14,7,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step183369 : Forces 14 118 17 [1,4,8,0,11,6,0,3,15,10,14,7,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step183370 : Forces 14 118 17 [1,4,8,16,11,6,0,3,15,10,14,7,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step183371 : Forces 14 118 17 [1,4,8,0,11,6,16,3,15,10,14,7,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step177757 : Forces 14 118 16 [1,4,8,0,11,6,0,3,15,10,14,7,2] [] Required := by
  refine splitGap ?_ step183369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183370⟩, True.intro⟩, True.intro⟩, step183371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168423 : Forces 14 118 15 [1,4,8,0,11,6,0,3,0,10,14,7,2] [] Required := by
  refine splitGap ?_ step177754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177755⟩, True.intro⟩, True.intro⟩, step177756⟩, True.intro⟩, step177757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150810 : Forces 14 118 14 [1,4,8,0,11,6,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step168419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168420⟩, True.intro⟩, True.intro⟩, step168421⟩, True.intro⟩, step168422⟩, True.intro⟩, step168423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113893 : Forces 14 118 13 [1,4,8,0,11,6,0,3,0,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step150810
  decide +kernel

theorem step67396 : Forces 14 118 12 [1,4,8,0,11,6,0,3,0,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step113893
  decide +kernel

theorem step67397 : Forces 14 118 12 [1,4,8,0,0,6,11,3,0,10,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a2a525025271e68841842082102),(476,p 0x1ab59325281a2108),(952,p 0x1325281a2108)] ?_
  decide +kernel

theorem step67398 : Forces 14 118 12 [1,4,8,0,0,6,0,3,11,10,0,7,2] [] Required := by
  refine priced 10004 [(663,p 0x366ad435691ab41528e62668c41862083102),(301,p 0xd9ab51320e61a58841842082102),(241,p 0x5ad64c83986922106)] ?_
  decide +kernel

theorem step67399 : Forces 14 118 12 [1,4,8,0,0,6,0,3,0,10,11,7,2] [] Required := by
  refine priced 10001 [(588,p 0xb94941320e61e68841842082102),(588,p 0xb94941120e61a58841842082102),(589,p 0xa94941120e61a58841842082102),(588,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step35462 : Forces 14 118 11 [1,4,8,0,0,6,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step67394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67395⟩, step67396⟩, True.intro⟩, step67397⟩, True.intro⟩, step67398⟩, True.intro⟩, step67399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35463 : Forces 14 118 11 [1,4,8,0,0,6,0,3,0,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x2e992940839c6922106)] ?_
  decide +kernel

theorem step18810 : Forces 14 118 10 [1,4,8,0,0,6,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step35457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35458⟩, step35459⟩, True.intro⟩, step35460⟩, True.intro⟩, step35461⟩, step35462⟩, step35463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9702 : Forces 14 118 9 [1,4,8,0,0,6,0,3,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18810
  decide +kernel

theorem step35464 : Forces 14 118 11 [1,4,0,8,0,6,0,3,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step35465 : Forces 14 118 11 [1,4,10,8,0,6,0,3,0,0,0,7,2] [] Required := by
  refine priced 9999 [(270,p 0x6db6cd4a0a94731320a40c51862883142),(406,p 0xdb6a94941320e61a3148),(135,p 0xdb2a94941320e61a3148),(405,p 0xdb2a94941120e61a3148),(541,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step35466 : Forces 14 118 11 [1,4,0,8,10,6,0,3,0,0,0,7,2] [] Required := by
  refine priced 10003 [(208,p 0x6db6cd4a0a94730939449c834618830c2),(521,p 0x6db6cb4a0992730839441c834618830c2),(209,p 0x6db5ca4a0992730839439c824418820c2)] ?_
  decide +kernel

theorem step35467 : Forces 14 118 11 [1,4,0,8,0,6,10,3,0,0,0,7,2] [] Required := by
  refine priced 10001 [(85,p 0x6db5ca4a04a4e25262241482c518828c2),(599,p 0x6db5ca4a04a4e252622394824418820c2),(85,p 0x6db54a4a04a4e252622394824418820c2),(428,p 0x6db54a4a04a4e25261e314824418820c2),(427,p 0x36caa525025271e314824418820c2)] ?_
  decide +kernel

theorem step35468 : Forces 14 118 11 [1,4,0,8,0,6,0,3,10,0,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa41528e626414834618830c2),(416,p 0x6db294914a41320e61e314824418820c2),(417,p 0x6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step35469 : Forces 14 118 11 [1,4,0,8,0,6,0,3,0,10,0,7,2] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d96941528e622394834618830c2),(256,p 0x6cd5a8b94941320e61e314824418820c2),(513,p 0x6cd5a8a94941320e61e314824418820c2),(128,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step67400 : Forces 14 118 12 [1,4,0,8,0,6,0,3,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67401 : Forces 14 118 12 [1,4,11,8,0,6,0,3,0,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step67402 : Forces 14 118 12 [1,4,0,8,11,6,0,3,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step67403 : Forces 14 118 12 [1,4,0,8,0,6,11,3,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step67404 : Forces 14 118 12 [1,4,0,8,0,6,0,3,11,0,10,7,2] [] Required := by
  refine priced 84 [(1,p 0x1b35491aa41728e626414834618830c2),(3,p 0x1b35491aa41528e626414834618830c2),(1,p 0x1b2d4914a41324e61a314824418820c2),(5,p 0x17294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step67405 : Forces 14 118 12 [1,4,0,8,0,6,0,3,0,11,10,7,2] [] Required := by
  refine priced 10002 [(68,p 0xd9a941728e626414834618830c2),(272,p 0xd9a941524e622414834618830c2),(68,p 0xd9a941524e62241482c518828c2),(885,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step35470 : Forces 14 118 11 [1,4,0,8,0,6,0,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step67400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67401⟩, True.intro⟩, step67402⟩, True.intro⟩, step67403⟩, True.intro⟩, step67404⟩, step67405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18811 : Forces 14 118 10 [1,4,0,8,0,6,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step35464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35465⟩, True.intro⟩, step35466⟩, True.intro⟩, step35467⟩, True.intro⟩, step35468⟩, step35469⟩, step35470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9703 : Forces 14 118 9 [1,4,0,8,0,6,0,3,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18811
  decide +kernel

theorem step35471 : Forces 14 118 11 [1,4,0,0,8,6,0,3,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step35472 : Forces 14 118 11 [1,4,10,0,8,6,0,3,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step35473 : Forces 14 118 11 [1,4,0,10,8,6,0,3,0,0,0,7,2] [] Required := by
  refine priced 10003 [(208,p 0x6db6cd4a0a94730939449c834618830c2),(521,p 0x6db6cb4a0992730839441c834618830c2),(209,p 0x6db5ca4a0992730839439c824418820c2)] ?_
  decide +kernel

theorem step35474 : Forces 14 118 11 [1,4,0,0,8,6,10,3,0,0,0,7,2] [] Required := by
  refine priced 9997 [(150,p 0x6db6cd4a06a4e2d2614929344818840c2),(301,p 0x36daa5250252712930d24418820c2),(677,p 0x1b6d5292812938d24418820c2),(301,p 0x1b5d5292812938b24318818c2),(75,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step35475 : Forces 14 118 11 [1,4,0,0,8,6,0,3,10,0,0,7,2] [] Required := by
  refine priced 9997 [(60,p 0x6db35491aa41528e612729334618830c2),(119,p 0x6db35491aa41528e612729134618830c2),(416,p 0x6db35491aa41528e612728f34618830c2),(119,p 0x6db354916a41324e612728f34618830c2),(476,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step67406 : Forces 14 118 12 [1,4,0,0,8,6,0,3,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113894 : Forces 14 118 13 [1,4,11,0,8,6,0,3,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113895 : Forces 14 118 13 [1,4,11,12,8,6,0,3,0,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step113896 : Forces 14 118 13 [1,4,11,0,8,6,12,3,0,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step113897 : Forces 14 118 13 [1,4,11,0,8,6,0,3,12,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step150811 : Forces 14 118 14 [1,4,11,0,8,6,0,3,0,10,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150812 : Forces 14 118 14 [1,4,11,13,8,6,0,3,0,10,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step150813 : Forces 14 118 14 [1,4,11,0,8,6,13,3,0,10,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step150814 : Forces 14 118 14 [1,4,11,0,8,6,0,3,13,10,12,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step113898 : Forces 14 118 13 [1,4,11,0,8,6,0,3,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step150811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150812⟩, True.intro⟩, True.intro⟩, step150813⟩, True.intro⟩, step150814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67407 : Forces 14 118 12 [1,4,11,0,8,6,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step113894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113895⟩, True.intro⟩, True.intro⟩, step113896⟩, True.intro⟩, step113897⟩, True.intro⟩, step113898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67408 : Forces 14 118 12 [1,4,0,11,8,6,0,3,0,10,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x366ad46cd4a0a94730939441c834618830c2),(371,p 0x366ad464b4a0a92730839441c834618830c2),(123,p 0x366ad45ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step67409 : Forces 14 118 12 [1,4,0,0,8,6,11,3,0,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step67410 : Forces 14 118 12 [1,4,0,0,8,6,0,3,11,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step113899 : Forces 14 118 13 [1,4,0,0,8,6,0,3,0,10,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step150815 : Forces 14 118 14 [1,4,12,0,8,6,0,3,0,10,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150816 : Forces 14 118 14 [1,4,12,13,8,6,0,3,0,10,11,7,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step150817 : Forces 14 118 14 [1,4,12,0,8,6,13,3,0,10,11,7,2] [] Required := by
  refine collision 4 8 9 13 30 ?_
  decide +kernel

theorem step150818 : Forces 14 118 14 [1,4,12,0,8,6,0,3,13,10,11,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step113900 : Forces 14 118 13 [1,4,12,0,8,6,0,3,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step150815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150816⟩, True.intro⟩, True.intro⟩, step150817⟩, True.intro⟩, step150818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113901 : Forces 14 118 13 [1,4,0,12,8,6,0,3,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step113902 : Forces 14 118 13 [1,4,0,0,8,6,12,3,0,10,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step113903 : Forces 14 118 13 [1,4,0,0,8,6,0,3,12,10,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step67411 : Forces 14 118 12 [1,4,0,0,8,6,0,3,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step113899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113900⟩, step113901⟩, True.intro⟩, True.intro⟩, step113902⟩, True.intro⟩, step113903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35476 : Forces 14 118 11 [1,4,0,0,8,6,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step67406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67407⟩, step67408⟩, True.intro⟩, True.intro⟩, step67409⟩, True.intro⟩, step67410⟩, True.intro⟩, step67411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67412 : Forces 14 118 12 [1,4,0,0,8,6,0,3,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113904 : Forces 14 118 13 [1,4,11,0,8,6,0,3,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839478c41852082902),(2,p 0x1b54a4a0990730739468841842082102),(2,p 0xaa64a504473982108)] ?_
  decide +kernel

theorem step113905 : Forces 14 118 13 [1,4,11,12,8,6,0,3,0,0,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step113906 : Forces 14 118 13 [1,4,11,0,8,6,12,3,0,0,10,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step113907 : Forces 14 118 13 [1,4,11,0,8,6,0,3,12,0,10,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step150819 : Forces 14 118 14 [1,4,11,0,8,6,0,3,0,12,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150820 : Forces 14 118 14 [1,4,11,13,8,6,0,3,0,12,10,7,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step150821 : Forces 14 118 14 [1,4,11,0,8,6,13,3,0,12,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step150822 : Forces 14 118 14 [1,4,11,0,8,6,0,3,13,12,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step113908 : Forces 14 118 13 [1,4,11,0,8,6,0,3,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step150819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150820⟩, True.intro⟩, True.intro⟩, step150821⟩, True.intro⟩, step150822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67413 : Forces 14 118 12 [1,4,11,0,8,6,0,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step113904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113905⟩, True.intro⟩, True.intro⟩, step113906⟩, True.intro⟩, step113907⟩, step113908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67414 : Forces 14 118 12 [1,4,0,11,8,6,0,3,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step67415 : Forces 14 118 12 [1,4,0,0,8,6,11,3,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step67416 : Forces 14 118 12 [1,4,0,0,8,6,0,3,11,0,10,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step113909 : Forces 14 118 13 [1,4,0,0,8,6,0,3,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113910 : Forces 14 118 13 [1,4,12,0,8,6,0,3,0,11,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step113911 : Forces 14 118 13 [1,4,0,12,8,6,0,3,0,11,10,7,2] [] Required := by
  refine priced 10001 [(478,p 0x6cd4a0a92730939441c834618830c2),(192,p 0x6cb4a0992730839439c834618830c2),(239,p 0x2a4a5044839839ca24318818c2),(335,p 0x1325282241cc1c318818c2)] ?_
  decide +kernel

theorem step113912 : Forces 14 118 13 [1,4,0,0,8,6,12,3,0,11,10,7,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step113913 : Forces 14 118 13 [1,4,0,0,8,6,0,3,12,11,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step67417 : Forces 14 118 12 [1,4,0,0,8,6,0,3,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step113909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113910⟩, step113911⟩, True.intro⟩, True.intro⟩, step113912⟩, True.intro⟩, step113913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35477 : Forces 14 118 11 [1,4,0,0,8,6,0,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step67412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67413⟩, step67414⟩, True.intro⟩, True.intro⟩, step67415⟩, True.intro⟩, step67416⟩, step67417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18812 : Forces 14 118 10 [1,4,0,0,8,6,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step35471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35472⟩, step35473⟩, True.intro⟩, True.intro⟩, step35474⟩, True.intro⟩, step35475⟩, step35476⟩, step35477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9704 : Forces 14 118 9 [1,4,0,0,8,6,0,3,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18812
  decide +kernel

theorem step9705 : Forces 14 118 9 [1,4,0,0,0,6,8,3,0,0,0,7,2] [] Required := by
  refine priced 10000 [(230,p 0xdb6d9a940d49c6a4c55344818840c2),(804,p 0x6db54a4a04a4e3cd24418820c2),(345,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step35478 : Forces 14 118 11 [1,4,0,0,0,6,0,3,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step35479 : Forces 14 118 11 [1,4,10,0,0,6,0,3,8,0,0,7,2] [] Required := by
  refine priced 4999 [(211,p 0x6db35491aa41528e62688c41862083102),(90,p 0x6db35491aa41528e62668c41862083102),(181,p 0x6d7294914a41324e61a58841842082102),(60,p 0xd94a5111ce61a2108),(482,p 0x5ad6)] ?_
  decide +kernel

theorem step35480 : Forces 14 118 11 [1,4,0,10,0,6,0,3,8,0,0,7,2] [] Required := by
  refine priced 10004 [(463,p 0x6db35491aa41528e626414834618830c2),(93,p 0x6db314916a41524e61e314824418820c2),(648,p 0x6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step35481 : Forces 14 118 11 [1,4,0,0,10,6,0,3,8,0,0,7,2] [] Required := by
  refine priced 10004 [(145,p 0x6db35491aa41528e612729134618830c2),(435,p 0x6db35491aa41524e612729134618830c2),(145,p 0x6db35491aa41524e612728d34518828c2),(434,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step35482 : Forces 14 118 11 [1,4,0,0,0,6,10,3,8,0,0,7,2] [] Required := by
  refine priced 10000 [(215,p 0x6db35491aa40b51c5a8c5533c718838c2),(215,p 0x1b6cb524529044d24418820c2),(753,p 0x1b6ca52452903cd24418820c2),(322,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step35483 : Forces 14 118 11 [1,4,0,0,0,6,0,3,8,10,0,7,2] [] Required := by
  refine priced 9998 [(567,p 0x6cd5a86ad235682a51cc4cf34618830c2),(103,p 0x6cd5a86ad22d682a49cc3cd24418820c2),(206,p 0x366ad42d692a49cc3cd24418820c2),(103,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step113914 : Forces 14 118 13 [1,4,0,0,0,6,0,3,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step113915 : Forces 14 118 13 [1,4,12,0,0,6,0,3,8,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step113916 : Forces 14 118 13 [1,4,0,12,0,6,0,3,8,0,10,7,2] [] Required := by
  refine priced 10005 [(556,p 0x1b35491aa41528e626414834618830c2),(555,p 0x17294914a41320e61a294824418820c2)] ?_
  decide +kernel

theorem step113917 : Forces 14 118 13 [1,4,0,0,12,6,0,3,8,0,10,7,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0x294a1073891c318818c2)] ?_
  decide +kernel

theorem step113918 : Forces 14 118 13 [1,4,0,0,0,6,12,3,8,0,10,7,2] [] Required := by
  refine priced 10000 [(174,p 0x1b354916a40a51c528c4cf2c418820c2),(956,p 0x64b52452903cd24418820c2),(696,p 0x2e52923cd24318818c2),(87,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step113919 : Forces 14 118 13 [1,4,0,0,0,6,0,3,8,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step67418 : Forces 14 118 12 [1,4,0,0,0,6,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step113914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113915⟩, step113916⟩, step113917⟩, True.intro⟩, step113918⟩, True.intro⟩, True.intro⟩, step113919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35484 : Forces 14 118 11 [1,4,0,0,0,6,0,3,8,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step67418
  decide +kernel

theorem step18813 : Forces 14 118 10 [1,4,0,0,0,6,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step35478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35479⟩, step35480⟩, step35481⟩, True.intro⟩, step35482⟩, True.intro⟩, True.intro⟩, step35483⟩, step35484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9706 : Forces 14 118 9 [1,4,0,0,0,6,0,3,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18813
  decide +kernel

theorem step35485 : Forces 14 118 11 [1,4,0,0,0,6,0,3,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step67419 : Forces 14 118 12 [1,4,10,0,0,6,0,3,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step67420 : Forces 14 118 12 [1,4,10,11,0,6,0,3,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51529282641cc3c62902946),(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step113920 : Forces 14 118 13 [1,4,10,0,11,6,0,3,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113921 : Forces 14 118 13 [1,4,10,12,11,6,0,3,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step113922 : Forces 14 118 13 [1,4,10,0,11,6,12,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step113923 : Forces 14 118 13 [1,4,10,0,11,6,0,3,12,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step113924 : Forces 14 118 13 [1,4,10,0,11,6,0,3,0,8,12,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(833,p 0xa94941120e6122106)] ?_
  decide +kernel

theorem step67421 : Forces 14 118 12 [1,4,10,0,11,6,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step113920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113921⟩, True.intro⟩, True.intro⟩, step113922⟩, True.intro⟩, step113923⟩, True.intro⟩, step113924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67422 : Forces 14 118 12 [1,4,10,0,0,6,11,3,0,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67423 : Forces 14 118 12 [1,4,10,0,0,6,0,3,11,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step67424 : Forces 14 118 12 [1,4,10,0,0,6,0,3,0,8,11,7,2] [] Required := by
  refine priced 10000 [(556,p 0xb96941320e61e68841842082102),(555,p 0xa94941320e61e68841842082102),(556,p 0xa94941120e61a58841842082102),(277,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step35486 : Forces 14 118 11 [1,4,10,0,0,6,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step67419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67420⟩, step67421⟩, True.intro⟩, step67422⟩, True.intro⟩, step67423⟩, True.intro⟩, step67424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35487 : Forces 14 118 11 [1,4,0,10,0,6,0,3,0,8,0,7,2] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d96941528e622394834618830c2),(256,p 0x6cd5a8b94941320e61e314824418820c2),(513,p 0x6cd5a8a94941320e61e314824418820c2),(128,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step67425 : Forces 14 118 12 [1,4,0,0,10,6,0,3,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67426 : Forces 14 118 12 [1,4,11,0,10,6,0,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step67427 : Forces 14 118 12 [1,4,0,11,10,6,0,3,0,8,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x366ad46cd4a0a94730939441c834618830c2),(371,p 0x366ad464b4a0a92730839441c834618830c2),(123,p 0x366ad45ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step67428 : Forces 14 118 12 [1,4,0,0,10,6,11,3,0,8,0,7,2] [] Required := by
  refine priced 9996 [(270,p 0x366ad46cd4a05a4e292614929134618830c2),(991,p 0xd9ab515292812938d24418820c2),(90,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step67429 : Forces 14 118 12 [1,4,0,0,10,6,0,3,11,8,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e612728d34618830c2)] ?_
  decide +kernel

theorem step113925 : Forces 14 118 13 [1,4,0,0,10,6,0,3,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113926 : Forces 14 118 13 [1,4,12,0,10,6,0,3,0,8,11,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step113927 : Forces 14 118 13 [1,4,0,12,10,6,0,3,0,8,11,7,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step113928 : Forces 14 118 13 [1,4,0,0,10,6,12,3,0,8,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step113929 : Forces 14 118 13 [1,4,0,0,10,6,0,3,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step67430 : Forces 14 118 12 [1,4,0,0,10,6,0,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step113925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113926⟩, step113927⟩, True.intro⟩, True.intro⟩, step113928⟩, True.intro⟩, step113929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35488 : Forces 14 118 11 [1,4,0,0,10,6,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step67425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67426⟩, step67427⟩, True.intro⟩, True.intro⟩, step67428⟩, True.intro⟩, step67429⟩, True.intro⟩, step67430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35489 : Forces 14 118 11 [1,4,0,0,0,6,10,3,0,8,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step35490 : Forces 14 118 11 [1,4,0,0,0,6,0,3,10,8,0,7,2] [] Required := by
  refine priced 9998 [(567,p 0x6cd5a86ad235682a51cc4cf34618830c2),(103,p 0x6cd5a86ad22d682a49cc3cd24418820c2),(206,p 0x366ad42d692a49cc3cd24418820c2),(103,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step35491 : Forces 14 118 11 [1,4,0,0,0,6,0,3,0,8,10,7,2] [] Required := by
  refine priced 10002 [(313,p 0x1b35282a51cc45134618830c2),(624,p 0x1529282641cc3cd24418820c2),(625,p 0x1529282241cc34b24318818c2)] ?_
  decide +kernel

theorem step18814 : Forces 14 118 10 [1,4,0,0,0,6,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step35485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35486⟩, step35487⟩, step35488⟩, True.intro⟩, step35489⟩, True.intro⟩, step35490⟩, True.intro⟩, step35491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9707 : Forces 14 118 9 [1,4,0,0,0,6,0,3,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18814
  decide +kernel

theorem step35492 : Forces 14 118 11 [1,4,0,0,0,6,0,3,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step35493 : Forces 14 118 11 [1,4,10,0,0,6,0,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step67431 : Forces 14 118 12 [1,4,0,10,0,6,0,3,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67432 : Forces 14 118 12 [1,4,11,10,0,6,0,3,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step67433 : Forces 14 118 12 [1,4,0,10,11,6,0,3,0,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step67434 : Forces 14 118 12 [1,4,0,10,0,6,11,3,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step113930 : Forces 14 118 13 [1,4,0,10,0,6,0,3,11,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step113931 : Forces 14 118 13 [1,4,12,10,0,6,0,3,11,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113932 : Forces 14 118 13 [1,4,0,10,12,6,0,3,11,0,8,7,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step113933 : Forces 14 118 13 [1,4,0,10,0,6,12,3,11,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113934 : Forces 14 118 13 [1,4,0,10,0,6,0,3,11,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67435 : Forces 14 118 12 [1,4,0,10,0,6,0,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step113930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113931⟩, True.intro⟩, step113932⟩, True.intro⟩, step113933⟩, True.intro⟩, True.intro⟩, step113934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67436 : Forces 14 118 12 [1,4,0,10,0,6,0,3,0,11,8,7,2] [] Required := by
  refine priced 10001 [(294,p 0xd9a941728e626414834618830c2),(588,p 0xa94941320e61e314824418820c2),(589,p 0xa94941120e61a314824418818c2)] ?_
  decide +kernel

theorem step35494 : Forces 14 118 11 [1,4,0,10,0,6,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step67431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67432⟩, True.intro⟩, step67433⟩, True.intro⟩, step67434⟩, True.intro⟩, step67435⟩, step67436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67437 : Forces 14 118 12 [1,4,0,0,10,6,0,3,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67438 : Forces 14 118 12 [1,4,11,0,10,6,0,3,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step67439 : Forces 14 118 12 [1,4,0,11,10,6,0,3,0,0,8,7,2] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(527,p 0xdaa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step67440 : Forces 14 118 12 [1,4,0,0,10,6,11,3,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step67441 : Forces 14 118 12 [1,4,0,0,10,6,0,3,11,0,8,7,2] [] Required := by
  refine priced 9998 [(545,p 0x1b35491aa41524e612729134618830c2),(182,p 0x1b35491aa41524e612728d34518828c2),(546,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step113935 : Forces 14 118 13 [1,4,0,0,10,6,0,3,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step113936 : Forces 14 118 13 [1,4,12,0,10,6,0,3,0,11,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113937 : Forces 14 118 13 [1,4,0,12,10,6,0,3,0,11,8,7,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step113938 : Forces 14 118 13 [1,4,0,0,10,6,12,3,0,11,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113939 : Forces 14 118 13 [1,4,0,0,10,6,0,3,12,11,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step67442 : Forces 14 118 12 [1,4,0,0,10,6,0,3,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step113935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113936⟩, step113937⟩, True.intro⟩, True.intro⟩, step113938⟩, True.intro⟩, step113939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35495 : Forces 14 118 11 [1,4,0,0,10,6,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step67437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67438⟩, step67439⟩, True.intro⟩, True.intro⟩, step67440⟩, True.intro⟩, step67441⟩, step67442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35496 : Forces 14 118 11 [1,4,0,0,0,6,10,3,0,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b54a4a04a4e3cd24418820c2),(1,p 0xba64a503491c318818c2),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step67443 : Forces 14 118 12 [1,4,0,0,0,6,0,3,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step67444 : Forces 14 118 12 [1,4,11,0,0,6,0,3,10,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113940 : Forces 14 118 13 [1,4,0,11,0,6,0,3,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step113941 : Forces 14 118 13 [1,4,12,11,0,6,0,3,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113942 : Forces 14 118 13 [1,4,0,11,12,6,0,3,10,0,8,7,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step113943 : Forces 14 118 13 [1,4,0,11,0,6,12,3,10,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113944 : Forces 14 118 13 [1,4,0,11,0,6,0,3,10,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67445 : Forces 14 118 12 [1,4,0,11,0,6,0,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step113940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113941⟩, True.intro⟩, step113942⟩, True.intro⟩, step113943⟩, True.intro⟩, True.intro⟩, step113944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67446 : Forces 14 118 12 [1,4,0,0,11,6,0,3,10,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step67447 : Forces 14 118 12 [1,4,0,0,0,6,11,3,10,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step67448 : Forces 14 118 12 [1,4,0,0,0,6,0,3,10,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step35497 : Forces 14 118 11 [1,4,0,0,0,6,0,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step67443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67444⟩, step67445⟩, step67446⟩, True.intro⟩, step67447⟩, True.intro⟩, True.intro⟩, step67448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35498 : Forces 14 118 11 [1,4,0,0,0,6,0,3,0,10,8,7,2] [] Required := by
  refine priced 10002 [(1111,p 0x172d282641cc44d24418820c2),(556,p 0x1529282241cc34d24418820c2)] ?_
  decide +kernel

theorem step18815 : Forces 14 118 10 [1,4,0,0,0,6,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step35492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35493⟩, step35494⟩, step35495⟩, True.intro⟩, step35496⟩, True.intro⟩, step35497⟩, step35498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9708 : Forces 14 118 9 [1,4,0,0,0,6,0,3,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step18815
  decide +kernel

end Pure14L118
