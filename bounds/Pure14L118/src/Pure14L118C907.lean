import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4856 : Forces 14 118 8 [1,0,0,0,0,6,0,4,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5054939889e6962882),(2,p 0x36daa52504c839879a4922082),(2,p 0x36aa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21490 : Forces 14 118 10 [1,7,0,0,0,6,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step40088 : Forces 14 118 11 [1,7,9,0,0,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step40089 : Forces 14 118 11 [1,7,9,10,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step40090 : Forces 14 118 11 [1,7,9,0,10,6,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step40091 : Forces 14 118 11 [1,7,9,0,0,6,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step76777 : Forces 14 118 12 [1,7,9,0,0,6,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step124682 : Forces 14 118 13 [1,7,9,11,0,6,0,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step124683 : Forces 14 118 13 [1,7,9,11,12,6,0,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c8),(370,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step124684 : Forces 14 118 13 [1,7,9,11,0,6,12,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124685 : Forces 14 118 13 [1,7,9,11,0,6,0,4,10,12,0,3,2] [] Required := by
  refine priced 10003 [(469,p 0x1b356a1ab48d5a0a94731320a40c51862883142),(625,p 0xd9ab51320e61a3148),(156,p 0xd96b51320e61a2948)] ?_
  decide +kernel

theorem step124686 : Forces 14 118 13 [1,7,9,11,0,6,0,4,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76778 : Forces 14 118 12 [1,7,9,11,0,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step124682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124683⟩, True.intro⟩, step124684⟩, True.intro⟩, True.intro⟩, step124685⟩, step124686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76779 : Forces 14 118 12 [1,7,9,0,11,6,0,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step76780 : Forces 14 118 12 [1,7,9,0,0,6,11,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step124687 : Forces 14 118 13 [1,7,9,0,0,6,0,4,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step124688 : Forces 14 118 13 [1,7,9,12,0,6,0,4,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step124689 : Forces 14 118 13 [1,7,9,0,12,6,0,4,10,11,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124690 : Forces 14 118 13 [1,7,9,0,0,6,12,4,10,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124691 : Forces 14 118 13 [1,7,9,0,0,6,0,4,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76781 : Forces 14 118 12 [1,7,9,0,0,6,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step124687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124688⟩, step124689⟩, True.intro⟩, step124690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76782 : Forces 14 118 12 [1,7,9,0,0,6,0,4,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40092 : Forces 14 118 11 [1,7,9,0,0,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76778⟩, step76779⟩, True.intro⟩, step76780⟩, True.intro⟩, True.intro⟩, step76781⟩, step76782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76783 : Forces 14 118 12 [1,7,9,0,0,6,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step124692 : Forces 14 118 13 [1,7,9,11,0,6,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step124693 : Forces 14 118 13 [1,7,9,11,12,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step124694 : Forces 14 118 13 [1,7,9,11,0,6,12,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124695 : Forces 14 118 13 [1,7,9,11,0,6,0,4,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124696 : Forces 14 118 13 [1,7,9,11,0,6,0,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76784 : Forces 14 118 12 [1,7,9,11,0,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124693⟩, True.intro⟩, step124694⟩, True.intro⟩, step124695⟩, True.intro⟩, step124696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76785 : Forces 14 118 12 [1,7,9,0,11,6,0,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step76786 : Forces 14 118 12 [1,7,9,0,0,6,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step124697 : Forces 14 118 13 [1,7,9,0,0,6,0,4,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step124698 : Forces 14 118 13 [1,7,9,12,0,6,0,4,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step124699 : Forces 14 118 13 [1,7,9,0,12,6,0,4,11,10,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124700 : Forces 14 118 13 [1,7,9,0,0,6,12,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124701 : Forces 14 118 13 [1,7,9,0,0,6,0,4,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76787 : Forces 14 118 12 [1,7,9,0,0,6,0,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step124697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124698⟩, step124699⟩, True.intro⟩, step124700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76788 : Forces 14 118 12 [1,7,9,0,0,6,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40093 : Forces 14 118 11 [1,7,9,0,0,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76784⟩, step76785⟩, True.intro⟩, step76786⟩, True.intro⟩, step76787⟩, True.intro⟩, step76788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40094 : Forces 14 118 11 [1,7,9,0,0,6,0,4,0,0,10,3,2] [] Required := by
  refine priced 10001 [(417,p 0x36a94941120e61a68841842082102),(416,p 0x36a92941120e61a68841842082102),(417,p 0x36a92941120e61a58841842082102),(417,p 0x2e992940f1ce61a2108),(1666,p 0x2a992940f1ce61a2108),(417,p 0xaa64a501ce71a2108),(417,p 0xaa64a501ce7162108)] ?_
  decide +kernel

theorem step21491 : Forces 14 118 10 [1,7,9,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40089⟩, step40090⟩, True.intro⟩, step40091⟩, True.intro⟩, step40092⟩, step40093⟩, step40094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40095 : Forces 14 118 11 [1,7,0,9,0,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step40096 : Forces 14 118 11 [1,7,10,9,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step40097 : Forces 14 118 11 [1,7,0,9,10,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x6db6cd4a0a92730939441c834618830c2),(1,p 0x6db6cd4a0992730839441c834618830c2),(2,p 0x6db54a4a0990730839439c82c418820c2)] ?_
  decide +kernel

theorem step40098 : Forces 14 118 11 [1,7,0,9,0,6,10,4,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step76789 : Forces 14 118 12 [1,7,0,9,0,6,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step124702 : Forces 14 118 13 [1,7,11,9,0,6,0,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step124703 : Forces 14 118 13 [1,7,11,9,12,6,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124704 : Forces 14 118 13 [1,7,11,9,0,6,12,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step124705 : Forces 14 118 13 [1,7,11,9,0,6,0,4,10,12,0,3,2] [] Required := by
  refine priced 10003 [(469,p 0x1b356a1ab48d5a0a94731320a40c51862883142),(625,p 0xd9ab51320e61a3148),(156,p 0xd96b51320e61a2948)] ?_
  decide +kernel

theorem step156622 : Forces 14 118 14 [1,7,11,9,0,6,0,4,10,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step156623 : Forces 14 118 14 [1,7,11,9,13,6,0,4,10,0,12,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step156624 : Forces 14 118 14 [1,7,11,9,0,6,13,4,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step156625 : Forces 14 118 14 [1,7,11,9,0,6,0,4,10,13,12,3,2] [] Required := by
  refine collision 0 4 9 12 28 ?_
  decide +kernel

theorem step124706 : Forces 14 118 13 [1,7,11,9,0,6,0,4,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step156622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156623⟩, True.intro⟩, step156624⟩, True.intro⟩, True.intro⟩, step156625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76790 : Forces 14 118 12 [1,7,11,9,0,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step124702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124703⟩, True.intro⟩, step124704⟩, True.intro⟩, True.intro⟩, step124705⟩, step124706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76791 : Forces 14 118 12 [1,7,0,9,11,6,0,4,10,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step76792 : Forces 14 118 12 [1,7,0,9,0,6,11,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(261,p 0x36d9aa48d520528e29462649483c618830c2),(1043,p 0xdb6529229481e314824418820c2),(87,p 0x1b294a1a314824318818c2)] ?_
  decide +kernel

theorem step76793 : Forces 14 118 12 [1,7,0,9,0,6,0,4,10,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step76794 : Forces 14 118 12 [1,7,0,9,0,6,0,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40099 : Forces 14 118 11 [1,7,0,9,0,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76790⟩, True.intro⟩, step76791⟩, True.intro⟩, step76792⟩, True.intro⟩, True.intro⟩, step76793⟩, step76794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40100 : Forces 14 118 11 [1,7,0,9,0,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step76795 : Forces 14 118 12 [1,7,0,9,0,6,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step76796 : Forces 14 118 12 [1,7,11,9,0,6,0,4,0,0,10,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x6d529282241cc3462902946),(1428,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step124707 : Forces 14 118 13 [1,7,0,9,11,6,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124708 : Forces 14 118 13 [1,7,12,9,11,6,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step124709 : Forces 14 118 13 [1,7,0,9,11,6,12,4,0,0,10,3,2] [] Required := by
  refine priced 9997 [(333,p 0x6db35281493894984a4a34518828c2),(1000,p 0x1b5494a04a4e24418820c2),(667,p 0x154c94a018c6)] ?_
  decide +kernel

theorem step124710 : Forces 14 118 13 [1,7,0,9,11,6,0,4,12,0,10,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(238,p 0xa52841ce24318818c2),(477,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step124711 : Forces 14 118 13 [1,7,0,9,11,6,0,4,0,12,10,3,2] [] Required := by
  refine priced 9998 [(650,p 0x6cd4a0a92730839441c834618830c2),(82,p 0x2a525044839841ca2c418820c2),(325,p 0x2a4a5044839841ca24318818c2),(81,p 0x2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step76797 : Forces 14 118 12 [1,7,0,9,11,6,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step124707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124709⟩, True.intro⟩, step124710⟩, step124711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76798 : Forces 14 118 12 [1,7,0,9,0,6,11,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step76799 : Forces 14 118 12 [1,7,0,9,0,6,0,4,11,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step76800 : Forces 14 118 12 [1,7,0,9,0,6,0,4,0,11,10,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step40101 : Forces 14 118 11 [1,7,0,9,0,6,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step76795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76796⟩, True.intro⟩, step76797⟩, True.intro⟩, step76798⟩, True.intro⟩, step76799⟩, step76800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21492 : Forces 14 118 10 [1,7,0,9,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40096⟩, True.intro⟩, step40097⟩, True.intro⟩, step40098⟩, True.intro⟩, step40099⟩, step40100⟩, step40101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40102 : Forces 14 118 11 [1,7,0,0,9,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76801 : Forces 14 118 12 [1,7,10,0,9,6,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76802 : Forces 14 118 12 [1,7,10,11,9,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step76803 : Forces 14 118 12 [1,7,10,0,9,6,11,4,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step76804 : Forces 14 118 12 [1,7,10,0,9,6,0,4,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step124712 : Forces 14 118 13 [1,7,10,0,9,6,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124713 : Forces 14 118 13 [1,7,10,12,9,6,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step124714 : Forces 14 118 13 [1,7,10,0,9,6,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step124715 : Forces 14 118 13 [1,7,10,0,9,6,0,4,12,11,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124716 : Forces 14 118 13 [1,7,10,0,9,6,0,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76805 : Forces 14 118 12 [1,7,10,0,9,6,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124713⟩, True.intro⟩, True.intro⟩, step124714⟩, True.intro⟩, step124715⟩, True.intro⟩, step124716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124717 : Forces 14 118 13 [1,7,10,0,9,6,0,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839478c41852082902),(2,p 0x1b54a4a0990730739468841842082102),(2,p 0xaa64a504473982108)] ?_
  decide +kernel

theorem step124718 : Forces 14 118 13 [1,7,10,12,9,6,0,4,0,0,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c8),(2,p 0xdaa52504c839839ca),(2,p 0x55325282239cc)] ?_
  decide +kernel

theorem step124719 : Forces 14 118 13 [1,7,10,0,9,6,12,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step124720 : Forces 14 118 13 [1,7,10,0,9,6,0,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step124721 : Forces 14 118 13 [1,7,10,0,9,6,0,4,0,12,11,3,2] [] Required := by
  refine priced 16 [(1,p 0x54a4a0890730739468a41842082102),(2,p 0xa92941120e6162106),(3,p 0x992940739c2108)] ?_
  decide +kernel

theorem step76806 : Forces 14 118 12 [1,7,10,0,9,6,0,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step124717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124718⟩, True.intro⟩, True.intro⟩, step124719⟩, True.intro⟩, step124720⟩, step124721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40103 : Forces 14 118 11 [1,7,10,0,9,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76802⟩, True.intro⟩, True.intro⟩, step76803⟩, True.intro⟩, step76804⟩, step76805⟩, step76806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40104 : Forces 14 118 11 [1,7,0,10,9,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x6db6cd4a0a92730939441c834618830c2),(1,p 0x6db6cd4a0992730839441c834618830c2),(2,p 0x6db54a4a0990730839439c82c418820c2)] ?_
  decide +kernel

theorem step40105 : Forces 14 118 11 [1,7,0,0,9,6,10,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step40106 : Forces 14 118 11 [1,7,0,0,9,6,0,4,10,0,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x6db35491aa41528e612729134618830c2),(3,p 0x6db35491aa41524e612729134618830c2),(1,p 0x6db35491aa41524e612728d34518828c2),(4,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step76807 : Forces 14 118 12 [1,7,0,0,9,6,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124722 : Forces 14 118 13 [1,7,11,0,9,6,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124723 : Forces 14 118 13 [1,7,11,12,9,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step124724 : Forces 14 118 13 [1,7,11,0,9,6,12,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step124725 : Forces 14 118 13 [1,7,11,0,9,6,0,4,12,10,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x1b356a1ab48d5a0a94730939468c41852082902),(1,p 0x1ab59120e6122106)] ?_
  decide +kernel

theorem step124726 : Forces 14 118 13 [1,7,11,0,9,6,0,4,0,10,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step76808 : Forces 14 118 12 [1,7,11,0,9,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124723⟩, True.intro⟩, True.intro⟩, step124724⟩, True.intro⟩, step124725⟩, True.intro⟩, step124726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76809 : Forces 14 118 12 [1,7,0,11,9,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 9998 [(583,p 0x366ad46cd4a0a92730939441c834618830c2),(334,p 0x1b356a2a525044839841ca2c418820c2),(166,p 0x1b356a2a4a5044839841ca24318818c2)] ?_
  decide +kernel

theorem step76810 : Forces 14 118 12 [1,7,0,0,9,6,11,4,0,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step76811 : Forces 14 118 12 [1,7,0,0,9,6,0,4,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step76812 : Forces 14 118 12 [1,7,0,0,9,6,0,4,0,10,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step40107 : Forces 14 118 11 [1,7,0,0,9,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76808⟩, step76809⟩, True.intro⟩, True.intro⟩, step76810⟩, True.intro⟩, step76811⟩, True.intro⟩, step76812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40108 : Forces 14 118 11 [1,7,0,0,9,6,0,4,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step21493 : Forces 14 118 10 [1,7,0,0,9,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40103⟩, step40104⟩, True.intro⟩, True.intro⟩, step40105⟩, True.intro⟩, step40106⟩, step40107⟩, step40108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21494 : Forces 14 118 10 [1,7,0,0,0,6,9,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(91,p 0xdb6d9a940a49c524c4d12c418820c2),(457,p 0xdb6a94940a49c4a4c44f2c418820c2),(457,p 0xdb6a94940949c4a4c44d24418820c2),(411,p 0x6db54a4a04a4e3cd24418820c2),(319,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step40109 : Forces 14 118 11 [1,7,0,0,0,6,0,4,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step76813 : Forces 14 118 12 [1,7,10,0,0,6,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step124727 : Forces 14 118 13 [1,7,10,11,0,6,0,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step124728 : Forces 14 118 13 [1,7,10,11,12,6,0,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step124729 : Forces 14 118 13 [1,7,10,11,0,6,12,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step124730 : Forces 14 118 13 [1,7,10,11,0,6,0,4,9,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step124731 : Forces 14 118 13 [1,7,10,11,0,6,0,4,9,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76814 : Forces 14 118 12 [1,7,10,11,0,6,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step124727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124728⟩, True.intro⟩, step124729⟩, True.intro⟩, True.intro⟩, step124730⟩, step124731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76815 : Forces 14 118 12 [1,7,10,0,11,6,0,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step76816 : Forces 14 118 12 [1,7,10,0,0,6,11,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step76817 : Forces 14 118 12 [1,7,10,0,0,6,0,4,9,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e62678c41852082902)] ?_
  decide +kernel

theorem step76818 : Forces 14 118 12 [1,7,10,0,0,6,0,4,9,0,11,3,2] [] Required := by
  refine priced 16 [(2,p 0x1b294914a41320e61a68841842082102),(1,p 0x14a5111ce61a2108),(3,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step40110 : Forces 14 118 11 [1,7,10,0,0,6,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76814⟩, step76815⟩, True.intro⟩, step76816⟩, True.intro⟩, True.intro⟩, step76817⟩, step76818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76819 : Forces 14 118 12 [1,7,0,10,0,6,0,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step124732 : Forces 14 118 13 [1,7,11,10,0,6,0,4,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step124733 : Forces 14 118 13 [1,7,11,10,12,6,0,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step124734 : Forces 14 118 13 [1,7,11,10,0,6,12,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step124735 : Forces 14 118 13 [1,7,11,10,0,6,0,4,9,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step171790 : Forces 14 118 15 [1,7,11,10,0,6,0,4,9,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step184370 : Forces 14 118 17 [1,7,11,10,14,6,0,4,9,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184371 : Forces 14 118 17 [1,7,11,10,14,6,16,4,9,0,12,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step184372 : Forces 14 118 17 [1,7,11,10,14,6,0,4,9,16,12,3,2] [] Required := by
  refine collision 1 4 9 11 28 ?_
  decide +kernel

theorem step179905 : Forces 14 118 16 [1,7,11,10,14,6,0,4,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step184370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184371⟩, True.intro⟩, True.intro⟩, step184372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171791 : Forces 14 118 15 [1,7,11,10,14,6,0,4,9,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step179905
  decide +kernel

theorem step171792 : Forces 14 118 15 [1,7,11,10,0,6,14,4,9,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171793 : Forces 14 118 15 [1,7,11,10,0,6,0,4,9,14,12,3,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step156626 : Forces 14 118 14 [1,7,11,10,0,6,0,4,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step171790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171791⟩, True.intro⟩, step171792⟩, True.intro⟩, True.intro⟩, step171793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124736 : Forces 14 118 13 [1,7,11,10,0,6,0,4,9,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step156626
  decide +kernel

theorem step76820 : Forces 14 118 12 [1,7,11,10,0,6,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step124732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124733⟩, True.intro⟩, step124734⟩, True.intro⟩, True.intro⟩, step124735⟩, step124736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76821 : Forces 14 118 12 [1,7,0,10,11,6,0,4,9,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step76822 : Forces 14 118 12 [1,7,0,10,0,6,11,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(261,p 0x36d9aa48d520528e29462649483c618830c2),(1043,p 0xdb6529229481e314824418820c2),(87,p 0x1b294a1a314824318818c2)] ?_
  decide +kernel

theorem step76823 : Forces 14 118 12 [1,7,0,10,0,6,0,4,9,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step124737 : Forces 14 118 13 [1,7,0,10,0,6,0,4,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179906 : Forces 14 118 16 [1,7,12,10,0,6,0,4,9,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step186222 : Forces 14 118 18 [1,7,12,10,15,6,0,4,9,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186223 : Forces 14 118 18 [1,7,12,10,15,6,17,4,9,0,11,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step186224 : Forces 14 118 18 [1,7,12,10,15,6,0,4,9,17,11,3,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step184373 : Forces 14 118 17 [1,7,12,10,15,6,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step186222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186223⟩, True.intro⟩, True.intro⟩, step186224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179907 : Forces 14 118 16 [1,7,12,10,15,6,0,4,9,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184373
  decide +kernel

theorem step179908 : Forces 14 118 16 [1,7,12,10,0,6,15,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step179909 : Forces 14 118 16 [1,7,12,10,0,6,0,4,9,15,11,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step171794 : Forces 14 118 15 [1,7,12,10,0,6,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step179906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179907⟩, True.intro⟩, step179908⟩, True.intro⟩, True.intro⟩, step179909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156627 : Forces 14 118 14 [1,7,12,10,0,6,0,4,9,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171794
  decide +kernel

theorem step124738 : Forces 14 118 13 [1,7,12,10,0,6,0,4,9,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step156627
  decide +kernel

theorem step124739 : Forces 14 118 13 [1,7,0,10,12,6,0,4,9,0,11,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(238,p 0xa52841ce24318818c2),(477,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step124740 : Forces 14 118 13 [1,7,0,10,0,6,12,4,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step124741 : Forces 14 118 13 [1,7,0,10,0,6,0,4,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step76824 : Forces 14 118 12 [1,7,0,10,0,6,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step124737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124738⟩, True.intro⟩, step124739⟩, True.intro⟩, step124740⟩, True.intro⟩, True.intro⟩, step124741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40111 : Forces 14 118 11 [1,7,0,10,0,6,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76820⟩, True.intro⟩, step76821⟩, True.intro⟩, step76822⟩, True.intro⟩, True.intro⟩, step76823⟩, step76824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40112 : Forces 14 118 11 [1,7,0,0,10,6,0,4,9,0,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x6db35491aa41528e612729134618830c2),(3,p 0x6db35491aa41524e612729134618830c2),(1,p 0x6db35491aa41524e612728d34518828c2),(4,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step40113 : Forces 14 118 11 [1,7,0,0,0,6,10,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa40a51c528c4d134518828c2),(416,p 0x1b6ca52452903cd24418820c2),(834,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step40114 : Forces 14 118 11 [1,7,0,0,0,6,0,4,9,10,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40115 : Forces 14 118 11 [1,7,0,0,0,6,0,4,9,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21495 : Forces 14 118 10 [1,7,0,0,0,6,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step40109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40110⟩, step40111⟩, step40112⟩, True.intro⟩, step40113⟩, True.intro⟩, True.intro⟩, step40114⟩, step40115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40116 : Forces 14 118 11 [1,7,0,0,0,6,0,4,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step76825 : Forces 14 118 12 [1,7,10,0,0,6,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step124742 : Forces 14 118 13 [1,7,10,11,0,6,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step124743 : Forces 14 118 13 [1,7,10,11,12,6,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step124744 : Forces 14 118 13 [1,7,10,11,0,6,12,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step124745 : Forces 14 118 13 [1,7,10,11,0,6,0,4,12,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step124746 : Forces 14 118 13 [1,7,10,11,0,6,0,4,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76826 : Forces 14 118 12 [1,7,10,11,0,6,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124743⟩, True.intro⟩, step124744⟩, True.intro⟩, step124745⟩, True.intro⟩, step124746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76827 : Forces 14 118 12 [1,7,10,0,11,6,0,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step76828 : Forces 14 118 12 [1,7,10,0,0,6,11,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step76829 : Forces 14 118 12 [1,7,10,0,0,6,0,4,11,9,0,3,2] [] Required := by
  refine priced 196 [(8,p 0x366ad435691ab41528e62688c41862083102),(5,p 0x366ad435691ab41528e62268c41852082902),(4,p 0x1b356a16b49524e61e68841842082102),(2,p 0xd9ab51320e61a58841842082102)] ?_
  decide +kernel

theorem step76830 : Forces 14 118 12 [1,7,10,0,0,6,0,4,0,9,11,3,2] [] Required := by
  refine priced 9 [(1,p 0xa94941320e61e68841842082102),(1,p 0x2a52504473986962106)] ?_
  decide +kernel

theorem step40117 : Forces 14 118 11 [1,7,10,0,0,6,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76826⟩, step76827⟩, True.intro⟩, step76828⟩, True.intro⟩, step76829⟩, True.intro⟩, step76830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40118 : Forces 14 118 11 [1,7,0,10,0,6,0,4,0,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step76831 : Forces 14 118 12 [1,7,0,0,10,6,0,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step124747 : Forces 14 118 13 [1,7,11,0,10,6,0,4,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124748 : Forces 14 118 13 [1,7,11,12,10,6,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step124749 : Forces 14 118 13 [1,7,11,0,10,6,12,4,0,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step124750 : Forces 14 118 13 [1,7,11,0,10,6,0,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step124751 : Forces 14 118 13 [1,7,11,0,10,6,0,4,0,9,12,3,2] [] Required := by
  refine priced 10002 [(154,p 0x6cd4a0a92730839468c41852082902),(615,p 0x54a4a0890730739468a41842082102),(1385,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step76832 : Forces 14 118 12 [1,7,11,0,10,6,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step124747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124748⟩, True.intro⟩, True.intro⟩, step124749⟩, True.intro⟩, step124750⟩, True.intro⟩, step124751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76833 : Forces 14 118 12 [1,7,0,11,10,6,0,4,0,9,0,3,2] [] Required := by
  refine priced 9998 [(583,p 0x366ad46cd4a0a92730939441c834618830c2),(334,p 0x1b356a2a525044839841ca2c418820c2),(166,p 0x1b356a2a4a5044839841ca24318818c2)] ?_
  decide +kernel

theorem step76834 : Forces 14 118 12 [1,7,0,0,10,6,11,4,0,9,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0x366ad46cd4a0524e292612929134618830c2),(445,p 0xd9ab515292812938d2c418820c2),(555,p 0xd9ab515292812938d24318818c2)] ?_
  decide +kernel

theorem step76835 : Forces 14 118 12 [1,7,0,0,10,6,0,4,11,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step76836 : Forces 14 118 12 [1,7,0,0,10,6,0,4,0,9,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step40119 : Forces 14 118 11 [1,7,0,0,10,6,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76832⟩, step76833⟩, True.intro⟩, True.intro⟩, step76834⟩, True.intro⟩, step76835⟩, True.intro⟩, step76836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40120 : Forces 14 118 11 [1,7,0,0,0,6,10,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step40121 : Forces 14 118 11 [1,7,0,0,0,6,0,4,10,9,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step40122 : Forces 14 118 11 [1,7,0,0,0,6,0,4,0,9,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21496 : Forces 14 118 10 [1,7,0,0,0,6,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step40116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40117⟩, step40118⟩, step40119⟩, True.intro⟩, step40120⟩, True.intro⟩, step40121⟩, True.intro⟩, step40122⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
