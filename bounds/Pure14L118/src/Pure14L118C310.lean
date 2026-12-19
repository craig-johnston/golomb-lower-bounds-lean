import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29665 : Forces 14 118 11 [1,3,0,0,0,9,0,5,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step54832 : Forces 14 118 12 [1,3,10,0,0,9,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step54833 : Forces 14 118 12 [1,3,10,11,0,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad454a4a0990730f18a40a51852882942),(1429,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step94759 : Forces 14 118 13 [1,3,10,0,11,9,0,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94760 : Forces 14 118 13 [1,3,10,12,11,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step174776 : Forces 14 118 16 [1,3,10,0,11,9,12,5,0,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174777 : Forces 14 118 16 [1,3,10,15,11,9,12,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step174778 : Forces 14 118 16 [1,3,10,0,11,9,12,5,15,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step174779 : Forces 14 118 16 [1,3,10,0,11,9,12,5,0,7,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step163352 : Forces 14 118 15 [1,3,10,0,11,9,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step174776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174778⟩, True.intro⟩, step174779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137237 : Forces 14 118 14 [1,3,10,0,11,9,12,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163352
  decide +kernel

theorem step94761 : Forces 14 118 13 [1,3,10,0,11,9,12,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step137237
  decide +kernel

theorem step174780 : Forces 14 118 16 [1,3,10,0,11,9,0,5,12,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174781 : Forces 14 118 16 [1,3,10,15,11,9,0,5,12,7,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730939439c8)] ?_
  decide +kernel

theorem step174782 : Forces 14 118 16 [1,3,10,0,11,9,15,5,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 10 24 ?_
  decide +kernel

theorem step174783 : Forces 14 118 16 [1,3,10,0,11,9,0,5,12,7,15,6,2] [] Required := by
  refine priced 25 [(2,p 0xa94730939468c41862083102),(1,p 0x4473982108)] ?_
  decide +kernel

theorem step163353 : Forces 14 118 15 [1,3,10,0,11,9,0,5,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step174780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174781⟩, True.intro⟩, True.intro⟩, step174782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137238 : Forces 14 118 14 [1,3,10,0,11,9,0,5,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163353
  decide +kernel

theorem step94762 : Forces 14 118 13 [1,3,10,0,11,9,0,5,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step137238
  decide +kernel

theorem step94763 : Forces 14 118 13 [1,3,10,0,11,9,0,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step54834 : Forces 14 118 12 [1,3,10,0,11,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94760⟩, True.intro⟩, True.intro⟩, step94761⟩, True.intro⟩, step94762⟩, True.intro⟩, step94763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94764 : Forces 14 118 13 [1,3,10,0,0,9,11,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step94765 : Forces 14 118 13 [1,3,10,12,0,9,11,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step174784 : Forces 14 118 16 [1,3,10,0,12,9,11,5,0,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174785 : Forces 14 118 16 [1,3,10,15,12,9,11,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step174786 : Forces 14 118 16 [1,3,10,0,12,9,11,5,15,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174787 : Forces 14 118 16 [1,3,10,0,12,9,11,5,0,7,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step163354 : Forces 14 118 15 [1,3,10,0,12,9,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step174784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174786⟩, True.intro⟩, step174787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137239 : Forces 14 118 14 [1,3,10,0,12,9,11,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163354
  decide +kernel

theorem step94766 : Forces 14 118 13 [1,3,10,0,12,9,11,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step137239
  decide +kernel

theorem step94767 : Forces 14 118 13 [1,3,10,0,0,9,11,5,12,7,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e68841842082102),(1,p 0x2d6b1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step94768 : Forces 14 118 13 [1,3,10,0,0,9,11,5,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step54835 : Forces 14 118 12 [1,3,10,0,0,9,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94765⟩, step94766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94767⟩, True.intro⟩, step94768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94769 : Forces 14 118 13 [1,3,10,0,0,9,0,5,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step94770 : Forces 14 118 13 [1,3,10,12,0,9,0,5,11,7,0,6,2] [] Required := by
  refine priced 9998 [(323,p 0x1b356a1ab48d5a0a9473111ca40c51862883142),(322,p 0x1b356a1ab48c5a0a94731118a40c51862883142),(645,p 0xd96b51320e61a2948)] ?_
  decide +kernel

theorem step94771 : Forces 14 118 13 [1,3,10,0,12,9,0,5,11,7,0,6,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(277,p 0x1b356a1ab48d5a0a94730839468c41852082902),(556,p 0x39ce)] ?_
  decide +kernel

theorem step94772 : Forces 14 118 13 [1,3,10,0,0,9,12,5,11,7,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e68841842082102),(1,p 0x2d6b1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step94773 : Forces 14 118 13 [1,3,10,0,0,9,0,5,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step54836 : Forces 14 118 12 [1,3,10,0,0,9,0,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step94769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94770⟩, step94771⟩, True.intro⟩, step94772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54837 : Forces 14 118 12 [1,3,10,0,0,9,0,5,0,7,11,6,2] [] Required := by
  refine priced 10000 [(690,p 0xb96941320e61e68841842082102),(344,p 0xa94941320e61e68841842082102),(690,p 0xa94941120e61a58841842082102),(345,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step29666 : Forces 14 118 11 [1,3,10,0,0,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54833⟩, step54834⟩, True.intro⟩, step54835⟩, True.intro⟩, step54836⟩, True.intro⟩, step54837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54838 : Forces 14 118 12 [1,3,0,10,0,9,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54839 : Forces 14 118 12 [1,3,11,10,0,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 10001 [(270,p 0x366ad46cb4a0a9473111ca40c51862883142),(271,p 0x366ad454a4a0990730f18a40a51852882942),(135,p 0xd9ab51529282241cc3462902946),(1216,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step94774 : Forces 14 118 13 [1,3,0,10,11,9,0,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94775 : Forces 14 118 13 [1,3,12,10,11,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step94776 : Forces 14 118 13 [1,3,0,10,11,9,12,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step94777 : Forces 14 118 13 [1,3,0,10,11,9,0,5,12,7,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0xd9ab50d5a46ad054939841ca34618830c2)] ?_
  decide +kernel

theorem step94778 : Forces 14 118 13 [1,3,0,10,11,9,0,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step54840 : Forces 14 118 12 [1,3,0,10,11,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94776⟩, True.intro⟩, step94777⟩, True.intro⟩, step94778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94779 : Forces 14 118 13 [1,3,0,10,0,9,11,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94780 : Forces 14 118 13 [1,3,12,10,0,9,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step137240 : Forces 14 118 14 [1,3,0,10,12,9,11,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137241 : Forces 14 118 14 [1,3,13,10,12,9,11,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step137242 : Forces 14 118 14 [1,3,0,10,12,9,11,5,13,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step137243 : Forces 14 118 14 [1,3,0,10,12,9,11,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94781 : Forces 14 118 13 [1,3,0,10,12,9,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137242⟩, True.intro⟩, step137243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94782 : Forces 14 118 13 [1,3,0,10,0,9,11,5,12,7,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94783 : Forces 14 118 13 [1,3,0,10,0,9,11,5,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step54841 : Forces 14 118 12 [1,3,0,10,0,9,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94780⟩, True.intro⟩, step94781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94782⟩, True.intro⟩, step94783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54842 : Forces 14 118 12 [1,3,0,10,0,9,0,5,11,7,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41728e626414834618830c2),(1,p 0x366ad435691ab41528e626414834618830c2),(2,p 0xd9ab51320e61a314824418820c2),(1,p 0xd98b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step54843 : Forces 14 118 12 [1,3,0,10,0,9,0,5,0,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step29667 : Forces 14 118 11 [1,3,0,10,0,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54839⟩, True.intro⟩, step54840⟩, True.intro⟩, step54841⟩, True.intro⟩, step54842⟩, True.intro⟩, step54843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54844 : Forces 14 118 12 [1,3,0,0,10,9,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94784 : Forces 14 118 13 [1,3,11,0,10,9,0,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94785 : Forces 14 118 13 [1,3,11,12,10,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step137244 : Forces 14 118 14 [1,3,11,0,10,9,12,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step137245 : Forces 14 118 14 [1,3,11,13,10,9,12,5,0,7,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step181398 : Forces 14 118 17 [1,3,11,0,10,9,12,5,13,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181399 : Forces 14 118 17 [1,3,11,16,10,9,12,5,13,7,0,6,2] [] Required := by
  refine collision 2 5 6 10 37 ?_
  decide +kernel

theorem step181400 : Forces 14 118 17 [1,3,11,0,10,9,12,5,13,7,16,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174788 : Forces 14 118 16 [1,3,11,0,10,9,12,5,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step181398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163355 : Forces 14 118 15 [1,3,11,0,10,9,12,5,13,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step174788
  decide +kernel

theorem step137246 : Forces 14 118 14 [1,3,11,0,10,9,12,5,13,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step163355
  decide +kernel

theorem step137247 : Forces 14 118 14 [1,3,11,0,10,9,12,5,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94786 : Forces 14 118 13 [1,3,11,0,10,9,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137246⟩, True.intro⟩, step137247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94787 : Forces 14 118 13 [1,3,11,0,10,9,0,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step94788 : Forces 14 118 13 [1,3,11,0,10,9,0,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step54845 : Forces 14 118 12 [1,3,11,0,10,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94785⟩, True.intro⟩, True.intro⟩, step94786⟩, True.intro⟩, step94787⟩, True.intro⟩, step94788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94789 : Forces 14 118 13 [1,3,0,11,10,9,0,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94790 : Forces 14 118 13 [1,3,12,11,10,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step94791 : Forces 14 118 13 [1,3,0,11,10,9,12,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step94792 : Forces 14 118 13 [1,3,0,11,10,9,0,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step94793 : Forces 14 118 13 [1,3,0,11,10,9,0,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step54846 : Forces 14 118 12 [1,3,0,11,10,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94791⟩, True.intro⟩, step94792⟩, True.intro⟩, step94793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94794 : Forces 14 118 13 [1,3,0,0,10,9,11,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step94795 : Forces 14 118 13 [1,3,12,0,10,9,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step137248 : Forces 14 118 14 [1,3,0,12,10,9,11,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137249 : Forces 14 118 14 [1,3,13,12,10,9,11,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step137250 : Forces 14 118 14 [1,3,0,12,10,9,11,5,13,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step137251 : Forces 14 118 14 [1,3,0,12,10,9,11,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step94796 : Forces 14 118 13 [1,3,0,12,10,9,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137250⟩, True.intro⟩, step137251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94797 : Forces 14 118 13 [1,3,0,0,10,9,11,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step94798 : Forces 14 118 13 [1,3,0,0,10,9,11,5,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step54847 : Forces 14 118 12 [1,3,0,0,10,9,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94795⟩, step94796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94797⟩, True.intro⟩, step94798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54848 : Forces 14 118 12 [1,3,0,0,10,9,0,5,11,7,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step54849 : Forces 14 118 12 [1,3,0,0,10,9,0,5,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step29668 : Forces 14 118 11 [1,3,0,0,10,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54845⟩, step54846⟩, True.intro⟩, True.intro⟩, step54847⟩, True.intro⟩, step54848⟩, True.intro⟩, step54849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54850 : Forces 14 118 12 [1,3,0,0,0,9,10,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step54851 : Forces 14 118 12 [1,3,11,0,0,9,10,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step94799 : Forces 14 118 13 [1,3,0,11,0,9,10,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94800 : Forces 14 118 13 [1,3,12,11,0,9,10,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step137252 : Forces 14 118 14 [1,3,0,11,12,9,10,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137253 : Forces 14 118 14 [1,3,13,11,12,9,10,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step137254 : Forces 14 118 14 [1,3,0,11,12,9,10,5,13,7,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad02c518828c2),(278,p 0x366ad42c518828c2)] ?_
  decide +kernel

theorem step137255 : Forces 14 118 14 [1,3,0,11,12,9,10,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94801 : Forces 14 118 13 [1,3,0,11,12,9,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137254⟩, True.intro⟩, step137255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94802 : Forces 14 118 13 [1,3,0,11,0,9,10,5,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step94803 : Forces 14 118 13 [1,3,0,11,0,9,10,5,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step54852 : Forces 14 118 12 [1,3,0,11,0,9,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94800⟩, True.intro⟩, step94801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94802⟩, True.intro⟩, step94803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94804 : Forces 14 118 13 [1,3,0,0,11,9,10,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step94805 : Forces 14 118 13 [1,3,12,0,11,9,10,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step137256 : Forces 14 118 14 [1,3,0,12,11,9,10,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137257 : Forces 14 118 14 [1,3,13,12,11,9,10,5,0,7,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step137258 : Forces 14 118 14 [1,3,0,12,11,9,10,5,13,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step137259 : Forces 14 118 14 [1,3,0,12,11,9,10,5,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step94806 : Forces 14 118 13 [1,3,0,12,11,9,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137258⟩, True.intro⟩, step137259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94807 : Forces 14 118 13 [1,3,0,0,11,9,10,5,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step94808 : Forces 14 118 13 [1,3,0,0,11,9,10,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step54853 : Forces 14 118 12 [1,3,0,0,11,9,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94805⟩, step94806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94807⟩, True.intro⟩, step94808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54854 : Forces 14 118 12 [1,3,0,0,0,9,10,5,11,7,0,6,2] [] Required := by
  refine priced 33 [(1,p 0xd9ab50d5a46ad055134618830c2),(3,p 0x366ad43cd24418820c2),(1,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step54855 : Forces 14 118 12 [1,3,0,0,0,9,10,5,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step29669 : Forces 14 118 11 [1,3,0,0,0,9,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54851⟩, step54852⟩, step54853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54854⟩, True.intro⟩, step54855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29670 : Forces 14 118 11 [1,3,0,0,0,9,0,5,10,7,0,6,2] [] Required := by
  refine priced 10003 [(430,p 0x6cd5a86ad235682e51cc4cf34618830c2),(323,p 0x6cd5a86ad231682a51cc44d34518828c2),(215,p 0x1b2d6a2641cc34b24418820c2),(107,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step29671 : Forces 14 118 11 [1,3,0,0,0,9,0,5,0,7,10,6,2] [] Required := by
  refine priced 9998 [(161,p 0x1b35282e51cc4d134618830c2),(968,p 0x1729282241cc3cd24418820c2),(323,p 0x1529282241cc3cd24318818c2),(322,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step15938 : Forces 14 118 10 [1,3,0,0,0,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step29665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29666⟩, step29667⟩, step29668⟩, True.intro⟩, step29669⟩, True.intro⟩, step29670⟩, True.intro⟩, step29671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29672 : Forces 14 118 11 [1,3,0,0,0,0,9,5,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step29673 : Forces 14 118 11 [1,3,10,0,0,0,9,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step54856 : Forces 14 118 12 [1,3,0,10,0,0,9,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54857 : Forces 14 118 12 [1,3,11,10,0,0,9,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step94809 : Forces 14 118 13 [1,3,0,10,11,0,9,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94810 : Forces 14 118 13 [1,3,12,10,11,0,9,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step94811 : Forces 14 118 13 [1,3,0,10,11,12,9,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step94812 : Forces 14 118 13 [1,3,0,10,11,0,9,5,12,7,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step137260 : Forces 14 118 14 [1,3,0,10,11,0,9,5,0,7,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step137261 : Forces 14 118 14 [1,3,13,10,11,0,9,5,0,7,12,6,2] [] Required := by
  refine collision 0 4 9 13 27 ?_
  decide +kernel

theorem step137262 : Forces 14 118 14 [1,3,0,10,11,13,9,5,0,7,12,6,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step137263 : Forces 14 118 14 [1,3,0,10,11,0,9,5,13,7,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step94813 : Forces 14 118 13 [1,3,0,10,11,0,9,5,0,7,12,6,2] [] Required := by
  refine splitGap ?_ step137260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137261⟩, True.intro⟩, True.intro⟩, step137262⟩, True.intro⟩, True.intro⟩, step137263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54858 : Forces 14 118 12 [1,3,0,10,11,0,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94810⟩, True.intro⟩, True.intro⟩, step94811⟩, True.intro⟩, True.intro⟩, step94812⟩, True.intro⟩, step94813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94814 : Forces 14 118 13 [1,3,0,10,0,11,9,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94815 : Forces 14 118 13 [1,3,12,10,0,11,9,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step137264 : Forces 14 118 14 [1,3,0,10,12,11,9,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137265 : Forces 14 118 14 [1,3,13,10,12,11,9,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step137266 : Forces 14 118 14 [1,3,0,10,12,11,9,5,13,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step137267 : Forces 14 118 14 [1,3,0,10,12,11,9,5,0,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step94816 : Forces 14 118 13 [1,3,0,10,12,11,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137266⟩, True.intro⟩, step137267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94817 : Forces 14 118 13 [1,3,0,10,0,11,9,5,12,7,0,6,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step94818 : Forces 14 118 13 [1,3,0,10,0,11,9,5,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step54859 : Forces 14 118 12 [1,3,0,10,0,11,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94815⟩, True.intro⟩, step94816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94817⟩, True.intro⟩, step94818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54860 : Forces 14 118 12 [1,3,0,10,0,0,9,5,11,7,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step54861 : Forces 14 118 12 [1,3,0,10,0,0,9,5,0,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step29674 : Forces 14 118 11 [1,3,0,10,0,0,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54857⟩, True.intro⟩, step54858⟩, step54859⟩, True.intro⟩, True.intro⟩, step54860⟩, True.intro⟩, step54861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54862 : Forces 14 118 12 [1,3,0,0,10,0,9,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54863 : Forces 14 118 12 [1,3,11,0,10,0,9,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step94819 : Forces 14 118 13 [1,3,0,11,10,0,9,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94820 : Forces 14 118 13 [1,3,12,11,10,0,9,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step94821 : Forces 14 118 13 [1,3,0,11,10,12,9,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step94822 : Forces 14 118 13 [1,3,0,11,10,0,9,5,12,7,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step137268 : Forces 14 118 14 [1,3,0,11,10,0,9,5,0,7,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step137269 : Forces 14 118 14 [1,3,13,11,10,0,9,5,0,7,12,6,2] [] Required := by
  refine collision 1 4 9 13 27 ?_
  decide +kernel

theorem step137270 : Forces 14 118 14 [1,3,0,11,10,13,9,5,0,7,12,6,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step137271 : Forces 14 118 14 [1,3,0,11,10,0,9,5,13,7,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step94823 : Forces 14 118 13 [1,3,0,11,10,0,9,5,0,7,12,6,2] [] Required := by
  refine splitGap ?_ step137268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137269⟩, True.intro⟩, True.intro⟩, step137270⟩, True.intro⟩, True.intro⟩, step137271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54864 : Forces 14 118 12 [1,3,0,11,10,0,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94820⟩, True.intro⟩, True.intro⟩, step94821⟩, True.intro⟩, True.intro⟩, step94822⟩, True.intro⟩, step94823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94824 : Forces 14 118 13 [1,3,0,0,10,11,9,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step137272 : Forces 14 118 14 [1,3,12,0,10,11,9,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step137273 : Forces 14 118 14 [1,3,12,13,10,11,9,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step137274 : Forces 14 118 14 [1,3,12,0,10,11,9,5,13,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step137275 : Forces 14 118 14 [1,3,12,0,10,11,9,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94825 : Forces 14 118 13 [1,3,12,0,10,11,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137274⟩, True.intro⟩, step137275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137276 : Forces 14 118 14 [1,3,0,12,10,11,9,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137277 : Forces 14 118 14 [1,3,13,12,10,11,9,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step137278 : Forces 14 118 14 [1,3,0,12,10,11,9,5,13,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step137279 : Forces 14 118 14 [1,3,0,12,10,11,9,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94826 : Forces 14 118 13 [1,3,0,12,10,11,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137278⟩, True.intro⟩, step137279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94827 : Forces 14 118 13 [1,3,0,0,10,11,9,5,12,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step94828 : Forces 14 118 13 [1,3,0,0,10,11,9,5,0,7,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step54865 : Forces 14 118 12 [1,3,0,0,10,11,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94825⟩, step94826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94827⟩, True.intro⟩, step94828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54866 : Forces 14 118 12 [1,3,0,0,10,0,9,5,11,7,0,6,2] [] Required := by
  refine priced 9999 [(135,p 0x366ad435691ab40c59ca94629134618830c2),(270,p 0x1b356a1ab48d5a0a92628f34518828c2),(541,p 0x1b356a18b48b5a0990628d2c518828c2),(270,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step94829 : Forces 14 118 13 [1,3,0,0,10,0,9,5,0,7,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step94830 : Forces 14 118 13 [1,3,12,0,10,0,9,5,0,7,11,6,2] [] Required := by
  refine priced 10000 [(1333,p 0x5ca4a04a4e44731458841842082102),(667,p 0x2a4a5044731458841842082102)] ?_
  decide +kernel

theorem step137280 : Forces 14 118 14 [1,3,0,12,10,0,9,5,0,7,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step137281 : Forces 14 118 14 [1,3,13,12,10,0,9,5,0,7,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137282 : Forces 14 118 14 [1,3,0,12,10,13,9,5,0,7,11,6,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step137283 : Forces 14 118 14 [1,3,0,12,10,0,9,5,13,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step94831 : Forces 14 118 13 [1,3,0,12,10,0,9,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step137280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137281⟩, True.intro⟩, True.intro⟩, step137282⟩, True.intro⟩, True.intro⟩, step137283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94832 : Forces 14 118 13 [1,3,0,0,10,12,9,5,0,7,11,6,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step94833 : Forces 14 118 13 [1,3,0,0,10,0,9,5,12,7,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step54867 : Forces 14 118 12 [1,3,0,0,10,0,9,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step94829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94830⟩, step94831⟩, True.intro⟩, step94832⟩, True.intro⟩, True.intro⟩, step94833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29675 : Forces 14 118 11 [1,3,0,0,10,0,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54863⟩, step54864⟩, True.intro⟩, step54865⟩, True.intro⟩, True.intro⟩, step54866⟩, True.intro⟩, step54867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54868 : Forces 14 118 12 [1,3,0,0,0,10,9,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step54869 : Forces 14 118 12 [1,3,11,0,0,10,9,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step94834 : Forces 14 118 13 [1,3,0,11,0,10,9,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94835 : Forces 14 118 13 [1,3,12,11,0,10,9,5,0,7,0,6,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a2a5250292712931118a40a51852882942),(937,p 0x1b356a2a525025271e3148),(625,p 0x1b2d6a2a525025271e2948)] ?_
  decide +kernel

theorem step137284 : Forces 14 118 14 [1,3,0,11,12,10,9,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137285 : Forces 14 118 14 [1,3,13,11,12,10,9,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step137286 : Forces 14 118 14 [1,3,0,11,12,10,9,5,13,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step137287 : Forces 14 118 14 [1,3,0,11,12,10,9,5,0,7,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step94836 : Forces 14 118 13 [1,3,0,11,12,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137286⟩, True.intro⟩, step137287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94837 : Forces 14 118 13 [1,3,0,11,0,10,9,5,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step94838 : Forces 14 118 13 [1,3,0,11,0,10,9,5,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step54870 : Forces 14 118 12 [1,3,0,11,0,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94835⟩, True.intro⟩, step94836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94837⟩, True.intro⟩, step94838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94839 : Forces 14 118 13 [1,3,0,0,11,10,9,5,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step137288 : Forces 14 118 14 [1,3,12,0,11,10,9,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step137289 : Forces 14 118 14 [1,3,12,13,11,10,9,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step137290 : Forces 14 118 14 [1,3,12,0,11,10,9,5,13,7,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a868a41842082102),(834,p 0x6cd5a858841842082102)] ?_
  decide +kernel

theorem step137291 : Forces 14 118 14 [1,3,12,0,11,10,9,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94840 : Forces 14 118 13 [1,3,12,0,11,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137290⟩, True.intro⟩, step137291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137292 : Forces 14 118 14 [1,3,0,12,11,10,9,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step137293 : Forces 14 118 14 [1,3,13,12,11,10,9,5,0,7,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step137294 : Forces 14 118 14 [1,3,0,12,11,10,9,5,13,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step137295 : Forces 14 118 14 [1,3,0,12,11,10,9,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94841 : Forces 14 118 13 [1,3,0,12,11,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step137292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137294⟩, True.intro⟩, step137295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94842 : Forces 14 118 13 [1,3,0,0,11,10,9,5,12,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step94843 : Forces 14 118 13 [1,3,0,0,11,10,9,5,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step54871 : Forces 14 118 12 [1,3,0,0,11,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step94839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94840⟩, step94841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94842⟩, True.intro⟩, step94843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54872 : Forces 14 118 12 [1,3,0,0,0,10,9,5,11,7,0,6,2] [] Required := by
  refine priced 33 [(1,p 0xd9ab50d5a46ad055134618830c2),(3,p 0x366ad43cd24418820c2),(1,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step54873 : Forces 14 118 12 [1,3,0,0,0,10,9,5,0,7,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step29676 : Forces 14 118 11 [1,3,0,0,0,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step54868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54869⟩, step54870⟩, step54871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54872⟩, True.intro⟩, step54873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29677 : Forces 14 118 11 [1,3,0,0,0,0,9,5,10,7,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step29678 : Forces 14 118 11 [1,3,0,0,0,0,9,5,0,7,10,6,2] [] Required := by
  refine priced 4 [(1,p 0xa94941134b24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step15939 : Forces 14 118 10 [1,3,0,0,0,0,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step29672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29673⟩, step29674⟩, step29675⟩, step29676⟩, True.intro⟩, True.intro⟩, step29677⟩, True.intro⟩, step29678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15940 : Forces 14 118 10 [1,3,0,0,0,0,0,5,9,7,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xd9ab50d5a46ad05d54cf34618830c2),(1,p 0xd9ab50d5a46ad055544d34518828c2),(1,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step15941 : Forces 14 118 10 [1,3,0,0,0,0,0,5,0,7,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e52504d13cd24418820c2)] ?_
  decide +kernel

theorem step15942 : Forces 14 118 10 [1,3,0,0,0,0,0,5,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step15943 : Forces 14 118 10 [1,3,9,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

end Pure14L118
