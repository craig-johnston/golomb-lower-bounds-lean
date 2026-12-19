import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35678 : Forces 14 118 11 [1,4,0,0,9,7,0,3,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67767 : Forces 14 118 12 [1,4,10,0,9,7,0,3,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step67768 : Forces 14 118 12 [1,4,10,11,9,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step67769 : Forces 14 118 12 [1,4,10,0,9,7,11,3,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67770 : Forces 14 118 12 [1,4,10,0,9,7,0,3,11,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step114221 : Forces 14 118 13 [1,4,10,0,9,7,0,3,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114222 : Forces 14 118 13 [1,4,10,12,9,7,0,3,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114223 : Forces 14 118 13 [1,4,10,0,9,7,12,3,0,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114224 : Forces 14 118 13 [1,4,10,0,9,7,0,3,12,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step150941 : Forces 14 118 14 [1,4,10,0,9,7,0,3,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150942 : Forces 14 118 14 [1,4,10,13,9,7,0,3,0,11,12,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step150943 : Forces 14 118 14 [1,4,10,0,9,7,13,3,0,11,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step150944 : Forces 14 118 14 [1,4,10,0,9,7,0,3,13,11,12,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step114225 : Forces 14 118 13 [1,4,10,0,9,7,0,3,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step150941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150942⟩, True.intro⟩, True.intro⟩, step150943⟩, True.intro⟩, step150944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67771 : Forces 14 118 12 [1,4,10,0,9,7,0,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step114221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114222⟩, True.intro⟩, True.intro⟩, step114223⟩, True.intro⟩, step114224⟩, True.intro⟩, step114225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114226 : Forces 14 118 13 [1,4,10,0,9,7,0,3,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839478c41852082902),(2,p 0x1b54a4a0990730739468841842082102),(2,p 0xaa64a504473982108)] ?_
  decide +kernel

theorem step114227 : Forces 14 118 13 [1,4,10,12,9,7,0,3,0,0,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step114228 : Forces 14 118 13 [1,4,10,0,9,7,12,3,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step114229 : Forces 14 118 13 [1,4,10,0,9,7,0,3,12,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step150945 : Forces 14 118 14 [1,4,10,0,9,7,0,3,0,12,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150946 : Forces 14 118 14 [1,4,10,13,9,7,0,3,0,12,11,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step150947 : Forces 14 118 14 [1,4,10,0,9,7,13,3,0,12,11,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step150948 : Forces 14 118 14 [1,4,10,0,9,7,0,3,13,12,11,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step114230 : Forces 14 118 13 [1,4,10,0,9,7,0,3,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step150945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150946⟩, True.intro⟩, True.intro⟩, step150947⟩, True.intro⟩, step150948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67772 : Forces 14 118 12 [1,4,10,0,9,7,0,3,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step114226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114227⟩, True.intro⟩, True.intro⟩, step114228⟩, True.intro⟩, step114229⟩, step114230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35679 : Forces 14 118 11 [1,4,10,0,9,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step67767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67768⟩, True.intro⟩, True.intro⟩, step67769⟩, True.intro⟩, step67770⟩, step67771⟩, step67772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35680 : Forces 14 118 11 [1,4,0,10,9,7,0,3,0,0,0,6,2] [] Required := by
  refine priced 10001 [(645,p 0x6db6cc4a0a92730939441c834618830c2),(323,p 0x36daa52504c839841ca2c418820c2),(322,p 0x2e5294)] ?_
  decide +kernel

theorem step35681 : Forces 14 118 11 [1,4,0,0,9,7,10,3,0,0,0,6,2] [] Required := by
  refine priced 9996 [(165,p 0x6db6cd4a06a4e2d2614929344818840c2),(827,p 0x1b6d5292812938d24418820c2),(82,p 0x1b655292812938d24318818c2),(248,p 0x1b5d5292812938b24318818c2),(248,p 0x1b5d3252812938b1c318818c2)] ?_
  decide +kernel

theorem step35682 : Forces 14 118 11 [1,4,0,0,9,7,0,3,10,0,0,6,2] [] Required := by
  refine priced 9997 [(78,p 0x6db35491aa41728e614729134618830c2),(155,p 0x6db35491aa41528e612729134618830c2),(312,p 0x6db35491aa41524e612729134618830c2),(155,p 0x6db35491aa41524e612728d34618830c2),(506,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step67773 : Forces 14 118 12 [1,4,0,0,9,7,0,3,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67774 : Forces 14 118 12 [1,4,11,0,9,7,0,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step67775 : Forces 14 118 12 [1,4,0,11,9,7,0,3,0,10,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad46cd4a0a92730939441c834618830c2),(527,p 0x1b356a2a52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step67776 : Forces 14 118 12 [1,4,0,0,9,7,11,3,0,10,0,6,2] [] Required := by
  refine priced 9997 [(104,p 0x366ad46cd4a0624e292614929134618830c2),(417,p 0x1b356a2a5250292712930d2c418820c2),(833,p 0xd9ab515292812938d24418820c2),(208,p 0xd98b515292812938b24318818c2)] ?_
  decide +kernel

theorem step67777 : Forces 14 118 12 [1,4,0,0,9,7,0,3,11,10,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e612728d34618830c2)] ?_
  decide +kernel

theorem step114231 : Forces 14 118 13 [1,4,0,0,9,7,0,3,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step114232 : Forces 14 118 13 [1,4,12,0,9,7,0,3,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step114233 : Forces 14 118 13 [1,4,0,12,9,7,0,3,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step114234 : Forces 14 118 13 [1,4,0,0,9,7,12,3,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step114235 : Forces 14 118 13 [1,4,0,0,9,7,0,3,12,10,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step67778 : Forces 14 118 12 [1,4,0,0,9,7,0,3,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step114231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114232⟩, step114233⟩, True.intro⟩, True.intro⟩, step114234⟩, True.intro⟩, step114235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35683 : Forces 14 118 11 [1,4,0,0,9,7,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step67773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67774⟩, step67775⟩, True.intro⟩, True.intro⟩, step67776⟩, True.intro⟩, step67777⟩, True.intro⟩, step67778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35684 : Forces 14 118 11 [1,4,0,0,9,7,0,3,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step18905 : Forces 14 118 10 [1,4,0,0,9,7,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35679⟩, step35680⟩, True.intro⟩, True.intro⟩, step35681⟩, True.intro⟩, step35682⟩, step35683⟩, step35684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18906 : Forces 14 118 10 [1,4,0,0,0,7,9,3,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step35685 : Forces 14 118 11 [1,4,0,0,0,7,0,3,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step67779 : Forces 14 118 12 [1,4,10,0,0,7,0,3,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step67780 : Forces 14 118 12 [1,4,10,11,0,7,0,3,9,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x6d7294914a41320e61a3148),(1428,p 0x1b54a524529020e71a2948)] ?_
  decide +kernel

theorem step67781 : Forces 14 118 12 [1,4,10,0,11,7,0,3,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step67782 : Forces 14 118 12 [1,4,10,0,0,7,11,3,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67783 : Forces 14 118 12 [1,4,10,0,0,7,0,3,9,11,0,6,2] [] Required := by
  refine priced 10004 [(663,p 0x366ad435691ab41528e62668c41862083102),(301,p 0xd9ab51320e61a58841842082102),(241,p 0x5ad64c83986922106)] ?_
  decide +kernel

theorem step67784 : Forces 14 118 12 [1,4,10,0,0,7,0,3,9,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step35686 : Forces 14 118 11 [1,4,10,0,0,7,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step67779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67780⟩, step67781⟩, True.intro⟩, step67782⟩, True.intro⟩, True.intro⟩, step67783⟩, step67784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67785 : Forces 14 118 12 [1,4,0,10,0,7,0,3,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step67786 : Forces 14 118 12 [1,4,11,10,0,7,0,3,9,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x6d7294914a41320e61a3148),(1428,p 0x1b54a524529020e71a2948)] ?_
  decide +kernel

theorem step67787 : Forces 14 118 12 [1,4,0,10,11,7,0,3,9,0,0,6,2] [] Required := by
  refine priced 5001 [(373,p 0x36d9aa48d520a92730939441c834618830c2),(75,p 0x6d529492641cc2c418820c2)] ?_
  decide +kernel

theorem step67788 : Forces 14 118 12 [1,4,0,10,0,7,11,3,9,0,0,6,2] [] Required := by
  refine priced 9997 [(370,p 0x36d9aa48d5205a8e294626494834618830c2),(371,p 0xdb6529229481e314824418820c2),(555,p 0xdae529229481a314824418820c2),(741,p 0x5ad6)] ?_
  decide +kernel

theorem step67789 : Forces 14 118 12 [1,4,0,10,0,7,0,3,9,11,0,6,2] [] Required := by
  refine priced 10002 [(38,p 0x366ad435691ab41728e622414834618830c2),(537,p 0x366ad435691ab41528e622414834618830c2),(38,p 0x366ad435691ab41528e62241482c518828c2),(153,p 0x366ad4316916b41524e61a314824418820c2),(307,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step150949 : Forces 14 118 14 [1,4,0,10,0,7,0,3,9,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step150950 : Forces 14 118 14 [1,4,13,10,0,7,0,3,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150951 : Forces 14 118 14 [1,4,0,10,13,7,0,3,9,0,11,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492641cc24418820c2)] ?_
  decide +kernel

theorem step150952 : Forces 14 118 14 [1,4,0,10,0,7,13,3,9,0,11,6,2] [] Required := by
  refine priced 42 [(2,p 0xd9aa48d5205a8e294626414834618830c2),(3,p 0x2e529229481a314824418820c2)] ?_
  decide +kernel

theorem step150953 : Forces 14 118 14 [1,4,0,10,0,7,0,3,9,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step114236 : Forces 14 118 13 [1,4,0,10,0,7,0,3,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step150949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150950⟩, True.intro⟩, step150951⟩, True.intro⟩, step150952⟩, True.intro⟩, True.intro⟩, step150953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67790 : Forces 14 118 12 [1,4,0,10,0,7,0,3,9,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step114236
  decide +kernel

theorem step35687 : Forces 14 118 11 [1,4,0,10,0,7,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step67785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67786⟩, True.intro⟩, step67787⟩, True.intro⟩, step67788⟩, True.intro⟩, True.intro⟩, step67789⟩, step67790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35688 : Forces 14 118 11 [1,4,0,0,10,7,0,3,9,0,0,6,2] [] Required := by
  refine priced 9997 [(78,p 0x6db35491aa41728e614729134618830c2),(155,p 0x6db35491aa41528e612729134618830c2),(312,p 0x6db35491aa41524e612729134618830c2),(155,p 0x6db35491aa41524e612728d34618830c2),(506,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step35689 : Forces 14 118 11 [1,4,0,0,0,7,10,3,9,0,0,6,2] [] Required := by
  refine priced 10007 [(99,p 0x6db35491aa40d51c6a8c55334518828c2),(541,p 0x36d94a48a520528e44d24418820c2),(247,p 0x36b94a48a520528e44d24418820c2),(542,p 0x1b5ca52452903cd24418820c2),(344,p 0x3652943491c318818c2),(394,p 0x19294a162108)] ?_
  decide +kernel

theorem step35690 : Forces 14 118 11 [1,4,0,0,0,7,0,3,9,10,0,6,2] [] Required := by
  refine priced 10004 [(444,p 0x6cd5a86ad235682a51cc4cf34618830c2),(190,p 0x6cd5a86ad235682a49cc44d34518828c2),(152,p 0x366ad42d692a49cc44d24418820c2),(266,p 0x1b2d6a2641cc34b24418820c2),(89,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step67791 : Forces 14 118 12 [1,4,0,0,0,7,0,3,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step67792 : Forces 14 118 12 [1,4,11,0,0,7,0,3,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step150954 : Forces 14 118 14 [1,4,0,11,0,7,0,3,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step150955 : Forces 14 118 14 [1,4,13,11,0,7,0,3,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step168517 : Forces 14 118 15 [1,4,0,11,13,7,0,3,9,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168518 : Forces 14 118 15 [1,4,14,11,13,7,0,3,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step168519 : Forces 14 118 15 [1,4,0,11,13,7,14,3,9,0,10,6,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step168520 : Forces 14 118 15 [1,4,0,11,13,7,0,3,9,14,10,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step150956 : Forces 14 118 14 [1,4,0,11,13,7,0,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step168517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168519⟩, True.intro⟩, True.intro⟩, step168520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150957 : Forces 14 118 14 [1,4,0,11,0,7,13,3,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step150958 : Forces 14 118 14 [1,4,0,11,0,7,0,3,9,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step114237 : Forces 14 118 13 [1,4,0,11,0,7,0,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step150954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150955⟩, True.intro⟩, step150956⟩, True.intro⟩, step150957⟩, True.intro⟩, True.intro⟩, step150958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67793 : Forces 14 118 12 [1,4,0,11,0,7,0,3,9,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step114237
  decide +kernel

theorem step67794 : Forces 14 118 12 [1,4,0,0,11,7,0,3,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step67795 : Forces 14 118 12 [1,4,0,0,0,7,11,3,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step67796 : Forces 14 118 12 [1,4,0,0,0,7,0,3,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step35691 : Forces 14 118 11 [1,4,0,0,0,7,0,3,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step67791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67792⟩, step67793⟩, step67794⟩, True.intro⟩, step67795⟩, True.intro⟩, True.intro⟩, step67796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18907 : Forces 14 118 10 [1,4,0,0,0,7,0,3,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step35685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35686⟩, step35687⟩, step35688⟩, True.intro⟩, step35689⟩, True.intro⟩, True.intro⟩, step35690⟩, step35691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35692 : Forces 14 118 11 [1,4,0,0,0,7,0,3,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step67797 : Forces 14 118 12 [1,4,10,0,0,7,0,3,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step67798 : Forces 14 118 12 [1,4,10,11,0,7,0,3,0,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step114238 : Forces 14 118 13 [1,4,10,0,11,7,0,3,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114239 : Forces 14 118 13 [1,4,10,12,11,7,0,3,0,9,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step114240 : Forces 14 118 13 [1,4,10,0,11,7,12,3,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114241 : Forces 14 118 13 [1,4,10,0,11,7,0,3,12,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step114242 : Forces 14 118 13 [1,4,10,0,11,7,0,3,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step67799 : Forces 14 118 12 [1,4,10,0,11,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step114238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114239⟩, True.intro⟩, True.intro⟩, step114240⟩, True.intro⟩, step114241⟩, True.intro⟩, step114242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67800 : Forces 14 118 12 [1,4,10,0,0,7,11,3,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step67801 : Forces 14 118 12 [1,4,10,0,0,7,0,3,11,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step67802 : Forces 14 118 12 [1,4,10,0,0,7,0,3,0,9,11,6,2] [] Required := by
  refine priced 10000 [(556,p 0xb96941320e61e68841842082102),(555,p 0xa94941320e61e68841842082102),(556,p 0xa94941120e61a58841842082102),(277,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step35693 : Forces 14 118 11 [1,4,10,0,0,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step67797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67798⟩, step67799⟩, True.intro⟩, step67800⟩, True.intro⟩, step67801⟩, True.intro⟩, step67802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35694 : Forces 14 118 11 [1,4,0,10,0,7,0,3,0,9,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step67803 : Forces 14 118 12 [1,4,0,0,10,7,0,3,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step114243 : Forces 14 118 13 [1,4,11,0,10,7,0,3,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114244 : Forces 14 118 13 [1,4,11,12,10,7,0,3,0,9,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step114245 : Forces 14 118 13 [1,4,11,0,10,7,12,3,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step114246 : Forces 14 118 13 [1,4,11,0,10,7,0,3,12,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step150959 : Forces 14 118 14 [1,4,11,0,10,7,0,3,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step150960 : Forces 14 118 14 [1,4,11,13,10,7,0,3,0,9,12,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step150961 : Forces 14 118 14 [1,4,11,0,10,7,13,3,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step150962 : Forces 14 118 14 [1,4,11,0,10,7,0,3,13,9,12,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step114247 : Forces 14 118 13 [1,4,11,0,10,7,0,3,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step150959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150960⟩, True.intro⟩, True.intro⟩, step150961⟩, True.intro⟩, step150962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67804 : Forces 14 118 12 [1,4,11,0,10,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step114243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114244⟩, True.intro⟩, True.intro⟩, step114245⟩, True.intro⟩, step114246⟩, True.intro⟩, step114247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67805 : Forces 14 118 12 [1,4,0,11,10,7,0,3,0,9,0,6,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad46cd4a0a94730939441c834618830c2),(278,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a525044839841ca24418820c2)] ?_
  decide +kernel

theorem step67806 : Forces 14 118 12 [1,4,0,0,10,7,11,3,0,9,0,6,2] [] Required := by
  refine priced 9997 [(104,p 0x366ad46cd4a0624e292614929134618830c2),(417,p 0x1b356a2a5250292712930d2c418820c2),(833,p 0xd9ab515292812938d24418820c2),(208,p 0xd98b515292812938b24318818c2)] ?_
  decide +kernel

theorem step67807 : Forces 14 118 12 [1,4,0,0,10,7,0,3,11,9,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e612728d34618830c2)] ?_
  decide +kernel

theorem step67808 : Forces 14 118 12 [1,4,0,0,10,7,0,3,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step35695 : Forces 14 118 11 [1,4,0,0,10,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step67803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67804⟩, step67805⟩, True.intro⟩, True.intro⟩, step67806⟩, True.intro⟩, step67807⟩, True.intro⟩, step67808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35696 : Forces 14 118 11 [1,4,0,0,0,7,10,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step35697 : Forces 14 118 11 [1,4,0,0,0,7,0,3,10,9,0,6,2] [] Required := by
  refine priced 10004 [(444,p 0x6cd5a86ad235682a51cc4cf34618830c2),(190,p 0x6cd5a86ad235682a49cc44d34518828c2),(152,p 0x366ad42d692a49cc44d24418820c2),(266,p 0x1b2d6a2641cc34b24418820c2),(89,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step35698 : Forces 14 118 11 [1,4,0,0,0,7,0,3,0,9,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18908 : Forces 14 118 10 [1,4,0,0,0,7,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step35692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35693⟩, step35694⟩, step35695⟩, True.intro⟩, step35696⟩, True.intro⟩, step35697⟩, True.intro⟩, step35698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35699 : Forces 14 118 11 [1,4,0,0,0,7,0,3,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step35700 : Forces 14 118 11 [1,4,10,0,0,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step67809 : Forces 14 118 12 [1,4,0,10,0,7,0,3,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67810 : Forces 14 118 12 [1,4,11,10,0,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114248 : Forces 14 118 13 [1,4,0,10,11,7,0,3,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114249 : Forces 14 118 13 [1,4,12,10,11,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step114250 : Forces 14 118 13 [1,4,0,10,11,7,12,3,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step114251 : Forces 14 118 13 [1,4,0,10,11,7,0,3,12,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step114252 : Forces 14 118 13 [1,4,0,10,11,7,0,3,0,12,9,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step67811 : Forces 14 118 12 [1,4,0,10,11,7,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step114248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114250⟩, True.intro⟩, step114251⟩, step114252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67812 : Forces 14 118 12 [1,4,0,10,0,7,11,3,0,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b5cb4a04a4e252622314824418820c2),(1667,p 0x5d325281a29481c318818c2)] ?_
  decide +kernel

theorem step114253 : Forces 14 118 13 [1,4,0,10,0,7,0,3,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114254 : Forces 14 118 13 [1,4,12,10,0,7,0,3,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step114255 : Forces 14 118 13 [1,4,0,10,12,7,0,3,11,0,9,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step114256 : Forces 14 118 13 [1,4,0,10,0,7,12,3,11,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step114257 : Forces 14 118 13 [1,4,0,10,0,7,0,3,11,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67813 : Forces 14 118 12 [1,4,0,10,0,7,0,3,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step114253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114254⟩, True.intro⟩, step114255⟩, True.intro⟩, step114256⟩, True.intro⟩, True.intro⟩, step114257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114258 : Forces 14 118 13 [1,4,0,10,0,7,0,3,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step114259 : Forces 14 118 13 [1,4,12,10,0,7,0,3,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150963 : Forces 14 118 14 [1,4,0,10,12,7,0,3,0,11,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step150964 : Forces 14 118 14 [1,4,13,10,12,7,0,3,0,11,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150965 : Forces 14 118 14 [1,4,0,10,12,7,13,3,0,11,9,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step150966 : Forces 14 118 14 [1,4,0,10,12,7,0,3,13,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step114260 : Forces 14 118 13 [1,4,0,10,12,7,0,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step150963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150965⟩, True.intro⟩, step150966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114261 : Forces 14 118 13 [1,4,0,10,0,7,12,3,0,11,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step114262 : Forces 14 118 13 [1,4,0,10,0,7,0,3,12,11,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step67814 : Forces 14 118 12 [1,4,0,10,0,7,0,3,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step114258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114259⟩, True.intro⟩, step114260⟩, True.intro⟩, step114261⟩, True.intro⟩, step114262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35701 : Forces 14 118 11 [1,4,0,10,0,7,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step67809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67810⟩, True.intro⟩, step67811⟩, True.intro⟩, step67812⟩, True.intro⟩, step67813⟩, step67814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35702 : Forces 14 118 11 [1,4,0,0,10,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step35703 : Forces 14 118 11 [1,4,0,0,0,7,10,3,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step67815 : Forces 14 118 12 [1,4,0,0,0,7,0,3,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step67816 : Forces 14 118 12 [1,4,11,0,0,7,0,3,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step114263 : Forces 14 118 13 [1,4,0,11,0,7,0,3,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114264 : Forces 14 118 13 [1,4,12,11,0,7,0,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step114265 : Forces 14 118 13 [1,4,0,11,12,7,0,3,10,0,9,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step114266 : Forces 14 118 13 [1,4,0,11,0,7,12,3,10,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step114267 : Forces 14 118 13 [1,4,0,11,0,7,0,3,10,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67817 : Forces 14 118 12 [1,4,0,11,0,7,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step114263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114264⟩, True.intro⟩, step114265⟩, True.intro⟩, step114266⟩, True.intro⟩, True.intro⟩, step114267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67818 : Forces 14 118 12 [1,4,0,0,11,7,0,3,10,0,9,6,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0x294a1073891c318818c2)] ?_
  decide +kernel

theorem step67819 : Forces 14 118 12 [1,4,0,0,0,7,11,3,10,0,9,6,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40d51c528c4d12c518828c2),(1905,p 0x52942c91c318818c2),(2381,p 0x162108)] ?_
  decide +kernel

theorem step67820 : Forces 14 118 12 [1,4,0,0,0,7,0,3,10,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step35704 : Forces 14 118 11 [1,4,0,0,0,7,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step67815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67816⟩, step67817⟩, step67818⟩, True.intro⟩, step67819⟩, True.intro⟩, True.intro⟩, step67820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35705 : Forces 14 118 11 [1,4,0,0,0,7,0,3,0,10,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18909 : Forces 14 118 10 [1,4,0,0,0,7,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step35699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35700⟩, step35701⟩, step35702⟩, True.intro⟩, step35703⟩, True.intro⟩, step35704⟩, step35705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
