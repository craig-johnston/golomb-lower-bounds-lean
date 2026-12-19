import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35622 : Forces 14 118 11 [1,4,0,9,7,0,0,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step35623 : Forces 14 118 11 [1,4,10,9,7,0,0,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step35624 : Forces 14 118 11 [1,4,0,9,7,10,0,3,0,0,0,6,2] [] Required := by
  refine priced 9998 [(278,p 0x6db6cd4a0a92730939441c834618830c2),(139,p 0x6db6cd4a0a92730839441c834618830c2),(277,p 0x6db64b4a0a92730839441c834518828c2),(139,p 0x6db5ca4a0990730839439c82c518828c2),(139,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step67665 : Forces 14 118 12 [1,4,0,9,7,0,10,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step67666 : Forces 14 118 12 [1,4,11,9,7,0,10,3,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step67667 : Forces 14 118 12 [1,4,0,9,7,11,10,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step67668 : Forces 14 118 12 [1,4,0,9,7,0,10,3,11,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x36d98a48b520528e4c831441882c518828c2),(371,p 0x36d96a48b520528e4c831439882c518828c2),(370,p 0x36d96a48a520528e4c831431882c518828c2),(1111,p 0x5ad6)] ?_
  decide +kernel

theorem step67669 : Forces 14 118 12 [1,4,0,9,7,0,10,3,0,11,0,6,2] [] Required := by
  refine priced 10000 [(74,p 0x366ad46cd4a05a4e4c831441882c518828c2),(667,p 0x366ad45cb4a0524e4c831441882c518828c2),(370,p 0x366ad45cb4a0524e44831431882c518828c2),(741,p 0x5ad6)] ?_
  decide +kernel

theorem step114113 : Forces 14 118 13 [1,4,0,9,7,0,10,3,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114114 : Forces 14 118 13 [1,4,12,9,7,0,10,3,0,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step114115 : Forces 14 118 13 [1,4,0,9,7,12,10,3,0,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step168472 : Forces 14 118 15 [1,4,0,9,7,0,10,3,12,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168473 : Forces 14 118 15 [1,4,14,9,7,0,10,3,12,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168474 : Forces 14 118 15 [1,4,0,9,7,14,10,3,12,0,11,6,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d5205a8e34618830c2),(666,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step168475 : Forces 14 118 15 [1,4,0,9,7,0,10,3,12,14,11,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step150910 : Forces 14 118 14 [1,4,0,9,7,0,10,3,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step168472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168473⟩, True.intro⟩, True.intro⟩, step168474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114116 : Forces 14 118 13 [1,4,0,9,7,0,10,3,12,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step150910
  decide +kernel

theorem step114117 : Forces 14 118 13 [1,4,0,9,7,0,10,3,0,12,11,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6cb4a0524e4c831441882c518828c2),(277,p 0x64a4a0524e44831439882c518828c2),(278,p 0x5ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step67670 : Forces 14 118 12 [1,4,0,9,7,0,10,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step114113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114114⟩, True.intro⟩, True.intro⟩, step114115⟩, True.intro⟩, True.intro⟩, step114116⟩, step114117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35625 : Forces 14 118 11 [1,4,0,9,7,0,10,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67666⟩, True.intro⟩, True.intro⟩, step67667⟩, True.intro⟩, True.intro⟩, step67668⟩, step67669⟩, step67670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35626 : Forces 14 118 11 [1,4,0,9,7,0,0,3,10,0,0,6,2] [] Required := by
  refine priced 9999 [(533,p 0x6db35491aa4154c9314418834618830c2),(267,p 0x6db314916a4154c831431882c518828c2),(400,p 0x1b294a22318c1c318818c2)] ?_
  decide +kernel

theorem step35627 : Forces 14 118 11 [1,4,0,9,7,0,0,3,0,10,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9a94154c8314418834518828c2),(527,p 0x6cd5a8b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step35628 : Forces 14 118 11 [1,4,0,9,7,0,0,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step18896 : Forces 14 118 10 [1,4,0,9,7,0,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35623⟩, True.intro⟩, True.intro⟩, step35624⟩, step35625⟩, True.intro⟩, step35626⟩, step35627⟩, step35628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35629 : Forces 14 118 11 [1,4,0,0,7,9,0,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67671 : Forces 14 118 12 [1,4,10,0,7,9,0,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step67672 : Forces 14 118 12 [1,4,10,11,7,9,0,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step67673 : Forces 14 118 12 [1,4,10,0,7,9,11,3,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67674 : Forces 14 118 12 [1,4,10,0,7,9,0,3,11,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step114118 : Forces 14 118 13 [1,4,10,0,7,9,0,3,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114119 : Forces 14 118 13 [1,4,10,12,7,9,0,3,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114120 : Forces 14 118 13 [1,4,10,0,7,9,12,3,0,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114121 : Forces 14 118 13 [1,4,10,0,7,9,0,3,12,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step150911 : Forces 14 118 14 [1,4,10,0,7,9,0,3,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150912 : Forces 14 118 14 [1,4,10,13,7,9,0,3,0,11,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step150913 : Forces 14 118 14 [1,4,10,0,7,9,13,3,0,11,12,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step150914 : Forces 14 118 14 [1,4,10,0,7,9,0,3,13,11,12,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step114122 : Forces 14 118 13 [1,4,10,0,7,9,0,3,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step150911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150912⟩, True.intro⟩, True.intro⟩, step150913⟩, True.intro⟩, step150914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67675 : Forces 14 118 12 [1,4,10,0,7,9,0,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step114118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114119⟩, True.intro⟩, True.intro⟩, step114120⟩, True.intro⟩, step114121⟩, True.intro⟩, step114122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67676 : Forces 14 118 12 [1,4,10,0,7,9,0,3,0,0,11,6,2] [] Required := by
  refine priced 9998 [(714,p 0x1b5ca4a0990730839468c41852082902),(2143,p 0x2a992940839c2108),(714,p 0x2a992940739c2108),(2143,p 0x5294)] ?_
  decide +kernel

theorem step35630 : Forces 14 118 11 [1,4,10,0,7,9,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67672⟩, True.intro⟩, True.intro⟩, step67673⟩, True.intro⟩, step67674⟩, step67675⟩, step67676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35631 : Forces 14 118 11 [1,4,0,10,7,9,0,3,0,0,0,6,2] [] Required := by
  refine priced 9998 [(278,p 0x6db6cd4a0a92730939441c834618830c2),(139,p 0x6db6cd4a0a92730839441c834618830c2),(277,p 0x6db64b4a0a92730839441c834518828c2),(139,p 0x6db5ca4a0990730839439c82c518828c2),(139,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step35632 : Forces 14 118 11 [1,4,0,0,7,9,10,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x36daa5250252712930d24418820c2)] ?_
  decide +kernel

theorem step35633 : Forces 14 118 11 [1,4,0,0,7,9,0,3,10,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612729134618830c2),(666,p 0x1b294a1073891c318818c2)] ?_
  decide +kernel

theorem step67677 : Forces 14 118 12 [1,4,0,0,7,9,0,3,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67678 : Forces 14 118 12 [1,4,11,0,7,9,0,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step67679 : Forces 14 118 12 [1,4,0,11,7,9,0,3,0,10,0,6,2] [] Required := by
  refine priced 10004 [(469,p 0x366ad46cd4a0a94730939441c834618830c2),(469,p 0x1b356a2a52504c839841ca2c418820c2),(156,p 0xd9ab51529282241cc2c418820c2)] ?_
  decide +kernel

theorem step114123 : Forces 14 118 13 [1,4,0,0,7,9,11,3,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step114124 : Forces 14 118 13 [1,4,12,0,7,9,11,3,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step114125 : Forces 14 118 13 [1,4,0,12,7,9,11,3,0,10,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a8d96940a49c4a4c2c518828c2),(741,p 0x6cd5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step114126 : Forces 14 118 13 [1,4,0,0,7,9,11,3,12,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step114127 : Forces 14 118 13 [1,4,0,0,7,9,11,3,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step67680 : Forces 14 118 12 [1,4,0,0,7,9,11,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step114123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114124⟩, step114125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114126⟩, True.intro⟩, step114127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67681 : Forces 14 118 12 [1,4,0,0,7,9,0,3,11,10,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e612728d34618830c2)] ?_
  decide +kernel

theorem step114128 : Forces 14 118 13 [1,4,0,0,7,9,0,3,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step114129 : Forces 14 118 13 [1,4,12,0,7,9,0,3,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step114130 : Forces 14 118 13 [1,4,0,12,7,9,0,3,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step114131 : Forces 14 118 13 [1,4,0,0,7,9,12,3,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step114132 : Forces 14 118 13 [1,4,0,0,7,9,0,3,12,10,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step67682 : Forces 14 118 12 [1,4,0,0,7,9,0,3,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step114128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114129⟩, step114130⟩, True.intro⟩, True.intro⟩, step114131⟩, True.intro⟩, step114132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35634 : Forces 14 118 11 [1,4,0,0,7,9,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step67677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67678⟩, step67679⟩, True.intro⟩, True.intro⟩, step67680⟩, True.intro⟩, step67681⟩, True.intro⟩, step67682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35635 : Forces 14 118 11 [1,4,0,0,7,9,0,3,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step18897 : Forces 14 118 10 [1,4,0,0,7,9,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35630⟩, step35631⟩, True.intro⟩, True.intro⟩, step35632⟩, True.intro⟩, step35633⟩, step35634⟩, step35635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35636 : Forces 14 118 11 [1,4,0,0,7,0,9,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step35637 : Forces 14 118 11 [1,4,10,0,7,0,9,3,0,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6db5ca4a0524e4c831468a41852082902),(1,p 0x6db54a4a04a4e44831458a41842082102),(1,p 0xcaa99294063182108),(1,p 0x175494a4318c)] ?_
  decide +kernel

theorem step67683 : Forces 14 118 12 [1,4,0,10,7,0,9,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step67684 : Forces 14 118 12 [1,4,11,10,7,0,9,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step67685 : Forces 14 118 12 [1,4,0,10,7,11,9,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step67686 : Forces 14 118 12 [1,4,0,10,7,0,9,3,11,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x36d98a48b520528e4c831441882c518828c2),(371,p 0x36d96a48b520528e4c831439882c518828c2),(370,p 0x36d96a48a520528e4c831431882c518828c2),(1111,p 0x5ad6)] ?_
  decide +kernel

theorem step67687 : Forces 14 118 12 [1,4,0,10,7,0,9,3,0,11,0,6,2] [] Required := by
  refine priced 10000 [(74,p 0x366ad46cd4a05a4e4c831441882c518828c2),(667,p 0x366ad45cb4a0524e4c831441882c518828c2),(370,p 0x366ad45cb4a0524e44831431882c518828c2),(741,p 0x5ad6)] ?_
  decide +kernel

theorem step67688 : Forces 14 118 12 [1,4,0,10,7,0,9,3,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step35638 : Forces 14 118 11 [1,4,0,10,7,0,9,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67684⟩, True.intro⟩, True.intro⟩, step67685⟩, True.intro⟩, True.intro⟩, step67686⟩, step67687⟩, step67688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35639 : Forces 14 118 11 [1,4,0,0,7,10,9,3,0,0,0,6,2] [] Required := by
  refine priced 9996 [(165,p 0x6db6cd4a06a4e2d2614929344818840c2),(827,p 0x1b6d5292812938d24418820c2),(82,p 0x1b655292812938d24318818c2),(248,p 0x1b5d5292812938b24318818c2),(248,p 0x1b5d3252812938b1c318818c2)] ?_
  decide +kernel

theorem step67689 : Forces 14 118 12 [1,4,0,0,7,0,9,3,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step67690 : Forces 14 118 12 [1,4,11,0,7,0,9,3,10,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x36d96a48a520528e4c831468a41852082902),(1667,p 0x2e52943463142108),(833,p 0x5ca5282108),(834,p 0x2e5294),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step67691 : Forces 14 118 12 [1,4,0,11,7,0,9,3,10,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x36d98a48b520528e4c831441882c518828c2),(371,p 0x36d96a48b520528e4c831439882c518828c2),(370,p 0x36d96a48a520528e4c831431882c518828c2),(1111,p 0x5ad6)] ?_
  decide +kernel

theorem step67692 : Forces 14 118 12 [1,4,0,0,7,11,9,3,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step67693 : Forces 14 118 12 [1,4,0,0,7,0,9,3,10,11,0,6,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step67694 : Forces 14 118 12 [1,4,0,0,7,0,9,3,10,0,11,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c992629134518828c2),(1,p 0xa52878c628b1c318818c2),(1,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step35640 : Forces 14 118 11 [1,4,0,0,7,0,9,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step67689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67690⟩, step67691⟩, True.intro⟩, step67692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67693⟩, step67694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67695 : Forces 14 118 12 [1,4,0,0,7,0,9,3,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150915 : Forces 14 118 14 [1,4,11,0,7,0,9,3,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step150916 : Forces 14 118 14 [1,4,11,13,7,0,9,3,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step168476 : Forces 14 118 15 [1,4,11,0,7,13,9,3,0,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step168477 : Forces 14 118 15 [1,4,11,14,7,13,9,3,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step168478 : Forces 14 118 15 [1,4,11,0,7,13,9,3,14,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50b5a468a41852082902),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step168479 : Forces 14 118 15 [1,4,11,0,7,13,9,3,0,10,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step150917 : Forces 14 118 14 [1,4,11,0,7,13,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step168476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168478⟩, True.intro⟩, step168479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150918 : Forces 14 118 14 [1,4,11,0,7,0,9,3,13,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step168480 : Forces 14 118 15 [1,4,11,0,7,0,9,3,0,10,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step168481 : Forces 14 118 15 [1,4,11,14,7,0,9,3,0,10,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step168482 : Forces 14 118 15 [1,4,11,0,7,14,9,3,0,10,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step168483 : Forces 14 118 15 [1,4,11,0,7,0,9,3,14,10,13,6,2] [] Required := by
  refine priced 20 [(2,p 0x4c831468a41852082902),(1,p 0x3c73142908)] ?_
  decide +kernel

theorem step150919 : Forces 14 118 14 [1,4,11,0,7,0,9,3,0,10,13,6,2] [] Required := by
  refine splitGap ?_ step168480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168481⟩, True.intro⟩, step168482⟩, True.intro⟩, True.intro⟩, step168483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114133 : Forces 14 118 13 [1,4,11,0,7,0,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step150915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150916⟩, True.intro⟩, step150917⟩, True.intro⟩, True.intro⟩, step150918⟩, True.intro⟩, step150919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67696 : Forces 14 118 12 [1,4,11,0,7,0,9,3,0,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step114133
  decide +kernel

theorem step67697 : Forces 14 118 12 [1,4,0,11,7,0,9,3,0,10,0,6,2] [] Required := by
  refine priced 10000 [(74,p 0x366ad46cd4a05a4e4c831441882c518828c2),(667,p 0x366ad45cb4a0524e4c831441882c518828c2),(370,p 0x366ad45cb4a0524e44831431882c518828c2),(741,p 0x5ad6)] ?_
  decide +kernel

theorem step67698 : Forces 14 118 12 [1,4,0,0,7,11,9,3,0,10,0,6,2] [] Required := by
  refine priced 9997 [(104,p 0x366ad46cd4a0624e292614929134618830c2),(417,p 0x1b356a2a5250292712930d2c418820c2),(833,p 0xd9ab515292812938d24418820c2),(208,p 0xd98b515292812938b24318818c2)] ?_
  decide +kernel

theorem step67699 : Forces 14 118 12 [1,4,0,0,7,0,9,3,11,10,0,6,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step150920 : Forces 14 118 14 [1,4,0,0,7,0,9,3,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150921 : Forces 14 118 14 [1,4,13,0,7,0,9,3,0,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168484 : Forces 14 118 15 [1,4,0,13,7,0,9,3,0,10,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168485 : Forces 14 118 15 [1,4,14,13,7,0,9,3,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168486 : Forces 14 118 15 [1,4,0,13,7,14,9,3,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step168487 : Forces 14 118 15 [1,4,0,13,7,0,9,3,14,10,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step150922 : Forces 14 118 14 [1,4,0,13,7,0,9,3,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step168484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168485⟩, True.intro⟩, True.intro⟩, step168486⟩, True.intro⟩, True.intro⟩, step168487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150923 : Forces 14 118 14 [1,4,0,0,7,13,9,3,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step150924 : Forces 14 118 14 [1,4,0,0,7,0,9,3,13,10,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step114134 : Forces 14 118 13 [1,4,0,0,7,0,9,3,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step150920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150921⟩, step150922⟩, True.intro⟩, step150923⟩, True.intro⟩, True.intro⟩, step150924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67700 : Forces 14 118 12 [1,4,0,0,7,0,9,3,0,10,11,6,2] [] Required := by
  refine advance 6 8 ?_ step114134
  decide +kernel

theorem step35641 : Forces 14 118 11 [1,4,0,0,7,0,9,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step67695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67696⟩, step67697⟩, True.intro⟩, step67698⟩, True.intro⟩, True.intro⟩, step67699⟩, True.intro⟩, step67700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67701 : Forces 14 118 12 [1,4,0,0,7,0,9,3,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step67702 : Forces 14 118 12 [1,4,11,0,7,0,9,3,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step67703 : Forces 14 118 12 [1,4,0,11,7,0,9,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step67704 : Forces 14 118 12 [1,4,0,0,7,11,9,3,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step67705 : Forces 14 118 12 [1,4,0,0,7,0,9,3,11,0,10,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c992629134518828c2),(1,p 0xa52878c628b1c318818c2),(1,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step150925 : Forces 14 118 14 [1,4,0,0,7,0,9,3,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150926 : Forces 14 118 14 [1,4,13,0,7,0,9,3,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step168488 : Forces 14 118 15 [1,4,0,13,7,0,9,3,0,11,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168489 : Forces 14 118 15 [1,4,14,13,7,0,9,3,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step168490 : Forces 14 118 15 [1,4,0,13,7,14,9,3,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step168491 : Forces 14 118 15 [1,4,0,13,7,0,9,3,14,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step150927 : Forces 14 118 14 [1,4,0,13,7,0,9,3,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step168488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168489⟩, True.intro⟩, True.intro⟩, step168490⟩, True.intro⟩, True.intro⟩, step168491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150928 : Forces 14 118 14 [1,4,0,0,7,13,9,3,0,11,10,6,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step150929 : Forces 14 118 14 [1,4,0,0,7,0,9,3,13,11,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step114135 : Forces 14 118 13 [1,4,0,0,7,0,9,3,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step150925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150926⟩, step150927⟩, True.intro⟩, step150928⟩, True.intro⟩, True.intro⟩, step150929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67706 : Forces 14 118 12 [1,4,0,0,7,0,9,3,0,11,10,6,2] [] Required := by
  refine advance 6 8 ?_ step114135
  decide +kernel

theorem step35642 : Forces 14 118 11 [1,4,0,0,7,0,9,3,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step67701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67702⟩, step67703⟩, True.intro⟩, step67704⟩, True.intro⟩, True.intro⟩, step67705⟩, step67706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18898 : Forces 14 118 10 [1,4,0,0,7,0,9,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35637⟩, step35638⟩, True.intro⟩, step35639⟩, True.intro⟩, True.intro⟩, step35640⟩, step35641⟩, step35642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35643 : Forces 14 118 11 [1,4,0,0,7,0,0,3,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step35644 : Forces 14 118 11 [1,4,10,0,7,0,0,3,9,0,0,6,2] [] Required := by
  refine priced 10003 [(583,p 0x6db35491aa4154c931478c41862083102),(84,p 0x6db354918a4154c831468c41852082902),(83,p 0x36529444d18c5162106),(167,p 0xd94a5113463142108),(83,p 0x3652944463182108),(1083,p 0x2e52944463182108)] ?_
  decide +kernel

theorem step35645 : Forces 14 118 11 [1,4,0,10,7,0,0,3,9,0,0,6,2] [] Required := by
  refine priced 9999 [(533,p 0x6db35491aa4154c9314418834618830c2),(267,p 0x6db314916a4154c831431882c518828c2),(400,p 0x1b294a22318c1c318818c2)] ?_
  decide +kernel

theorem step35646 : Forces 14 118 11 [1,4,0,0,7,10,0,3,9,0,0,6,2] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step35647 : Forces 14 118 11 [1,4,0,0,7,0,10,3,9,0,0,6,2] [] Required := by
  refine priced 9999 [(233,p 0x6db35491aa40a51c992629134518828c2),(232,p 0x6db314916a40a51c992628d2c518828c2),(465,p 0x6db2d4916a40a51c992628d2c518828c2),(465,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step35648 : Forces 14 118 11 [1,4,0,0,7,0,0,3,9,10,0,6,2] [] Required := by
  refine priced 115 [(3,p 0x6cd5a86ad235682ea94629134618830c2),(2,p 0x6cd5a86ad235682e990628f34518828c2),(3,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step35649 : Forces 14 118 11 [1,4,0,0,7,0,0,3,9,0,10,6,2] [] Required := by
  refine priced 9998 [(163,p 0x366a9235482e992629334618830c2),(109,p 0x366a9235482e992628f34618830c2),(271,p 0x366a9235482e992628f34518828c2),(109,p 0x366a9235482a992628f34518828c2),(978,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step18899 : Forces 14 118 10 [1,4,0,0,7,0,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step35643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35644⟩, step35645⟩, True.intro⟩, step35646⟩, step35647⟩, True.intro⟩, True.intro⟩, step35648⟩, step35649⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
