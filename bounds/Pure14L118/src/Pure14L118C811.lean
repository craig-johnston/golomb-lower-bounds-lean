import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38394 : Forces 14 118 11 [1,6,8,0,0,4,9,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step38395 : Forces 14 118 11 [1,6,8,10,0,4,9,0,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c8420294a)] ?_
  decide +kernel

theorem step38396 : Forces 14 118 11 [1,6,8,0,10,4,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step38397 : Forces 14 118 11 [1,6,8,0,0,4,9,10,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6db54a4a04a4e25262268a41842082102),(1,p 0x6d55494a06922106)] ?_
  decide +kernel

theorem step72759 : Forces 14 118 12 [1,6,8,0,0,4,9,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step119834 : Forces 14 118 13 [1,6,8,11,0,4,9,0,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step119835 : Forces 14 118 13 [1,6,8,11,12,4,9,0,10,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step119836 : Forces 14 118 13 [1,6,8,11,0,4,9,12,10,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step183986 : Forces 14 118 17 [1,6,8,11,0,4,9,0,10,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step183987 : Forces 14 118 17 [1,6,8,11,16,4,9,0,10,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step183988 : Forces 14 118 17 [1,6,8,11,0,4,9,16,10,12,0,3,2] [] Required := by
  refine collision 0 4 7 9 26 ?_
  decide +kernel

theorem step183989 : Forces 14 118 17 [1,6,8,11,0,4,9,0,10,12,16,3,2] [] Required := by
  refine collision 2 4 10 12 19 ?_
  decide +kernel

theorem step178933 : Forces 14 118 16 [1,6,8,11,0,4,9,0,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step183986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183987⟩, True.intro⟩, True.intro⟩, step183988⟩, True.intro⟩, True.intro⟩, step183989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170170 : Forces 14 118 15 [1,6,8,11,0,4,9,0,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178933
  decide +kernel

theorem step153773 : Forces 14 118 14 [1,6,8,11,0,4,9,0,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170170
  decide +kernel

theorem step119837 : Forces 14 118 13 [1,6,8,11,0,4,9,0,10,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step153773
  decide +kernel

theorem step119838 : Forces 14 118 13 [1,6,8,11,0,4,9,0,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72760 : Forces 14 118 12 [1,6,8,11,0,4,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119835⟩, True.intro⟩, True.intro⟩, step119836⟩, True.intro⟩, step119837⟩, step119838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72761 : Forces 14 118 12 [1,6,8,0,11,4,9,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step72762 : Forces 14 118 12 [1,6,8,0,0,4,9,11,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x1b54a5246922106),(3334,p 0x294a162108)] ?_
  decide +kernel

theorem step119839 : Forces 14 118 13 [1,6,8,0,0,4,9,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step183990 : Forces 14 118 17 [1,6,8,12,0,4,9,0,10,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step183991 : Forces 14 118 17 [1,6,8,12,16,4,9,0,10,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step183992 : Forces 14 118 17 [1,6,8,12,0,4,9,16,10,11,0,3,2] [] Required := by
  refine collision 1 4 7 9 26 ?_
  decide +kernel

theorem step183993 : Forces 14 118 17 [1,6,8,12,0,4,9,0,10,11,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step178934 : Forces 14 118 16 [1,6,8,12,0,4,9,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step183990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183991⟩, True.intro⟩, True.intro⟩, step183992⟩, True.intro⟩, True.intro⟩, step183993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170171 : Forces 14 118 15 [1,6,8,12,0,4,9,0,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178934
  decide +kernel

theorem step153774 : Forces 14 118 14 [1,6,8,12,0,4,9,0,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170171
  decide +kernel

theorem step119840 : Forces 14 118 13 [1,6,8,12,0,4,9,0,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step153774
  decide +kernel

theorem step119841 : Forces 14 118 13 [1,6,8,0,12,4,9,0,10,11,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x1ab5884202108),(6667,p 0x84202108)] ?_
  decide +kernel

theorem step119842 : Forces 14 118 13 [1,6,8,0,0,4,9,12,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119843 : Forces 14 118 13 [1,6,8,0,0,4,9,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72763 : Forces 14 118 12 [1,6,8,0,0,4,9,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step119839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119840⟩, step119841⟩, True.intro⟩, True.intro⟩, step119842⟩, True.intro⟩, True.intro⟩, step119843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72764 : Forces 14 118 12 [1,6,8,0,0,4,9,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38398 : Forces 14 118 11 [1,6,8,0,0,4,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72760⟩, step72761⟩, True.intro⟩, True.intro⟩, step72762⟩, True.intro⟩, step72763⟩, step72764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72765 : Forces 14 118 12 [1,6,8,0,0,4,9,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step72766 : Forces 14 118 12 [1,6,8,11,0,4,9,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab5154c841c420c3c62902946),(3333,p 0x264210)] ?_
  decide +kernel

theorem step72767 : Forces 14 118 12 [1,6,8,0,11,4,9,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119844 : Forces 14 118 13 [1,6,8,0,0,4,9,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step119845 : Forces 14 118 13 [1,6,8,12,0,4,9,11,0,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step119846 : Forces 14 118 13 [1,6,8,0,12,4,9,11,0,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step119847 : Forces 14 118 13 [1,6,8,0,0,4,9,11,12,10,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xd5ac6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step119848 : Forces 14 118 13 [1,6,8,0,0,4,9,11,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72768 : Forces 14 118 12 [1,6,8,0,0,4,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119845⟩, step119846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119847⟩, True.intro⟩, step119848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119849 : Forces 14 118 13 [1,6,8,0,0,4,9,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step183994 : Forces 14 118 17 [1,6,8,12,0,4,9,0,11,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step183995 : Forces 14 118 17 [1,6,8,12,16,4,9,0,11,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step183996 : Forces 14 118 17 [1,6,8,12,0,4,9,16,11,10,0,3,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step183997 : Forces 14 118 17 [1,6,8,12,0,4,9,0,11,10,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step178935 : Forces 14 118 16 [1,6,8,12,0,4,9,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step183994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183995⟩, True.intro⟩, True.intro⟩, step183996⟩, True.intro⟩, True.intro⟩, step183997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170172 : Forces 14 118 15 [1,6,8,12,0,4,9,0,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178935
  decide +kernel

theorem step153775 : Forces 14 118 14 [1,6,8,12,0,4,9,0,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170172
  decide +kernel

theorem step119850 : Forces 14 118 13 [1,6,8,12,0,4,9,0,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step153775
  decide +kernel

theorem step119851 : Forces 14 118 13 [1,6,8,0,12,4,9,0,11,10,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x1ab5884202108),(6667,p 0x84202108)] ?_
  decide +kernel

theorem step119852 : Forces 14 118 13 [1,6,8,0,0,4,9,12,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119853 : Forces 14 118 13 [1,6,8,0,0,4,9,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72769 : Forces 14 118 12 [1,6,8,0,0,4,9,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119850⟩, step119851⟩, True.intro⟩, True.intro⟩, step119852⟩, True.intro⟩, True.intro⟩, step119853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72770 : Forces 14 118 12 [1,6,8,0,0,4,9,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38399 : Forces 14 118 11 [1,6,8,0,0,4,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72766⟩, step72767⟩, True.intro⟩, True.intro⟩, step72768⟩, step72769⟩, True.intro⟩, step72770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38400 : Forces 14 118 11 [1,6,8,0,0,4,9,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20700 : Forces 14 118 10 [1,6,8,0,0,4,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38395⟩, step38396⟩, True.intro⟩, True.intro⟩, step38397⟩, step38398⟩, step38399⟩, step38400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38401 : Forces 14 118 11 [1,6,8,0,0,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step38402 : Forces 14 118 11 [1,6,8,10,0,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step38403 : Forces 14 118 11 [1,6,8,0,10,4,0,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step38404 : Forces 14 118 11 [1,6,8,0,0,4,10,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step72771 : Forces 14 118 12 [1,6,8,0,0,4,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step72772 : Forces 14 118 12 [1,6,8,11,0,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step72773 : Forces 14 118 12 [1,6,8,0,11,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step72774 : Forces 14 118 12 [1,6,8,0,0,4,11,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step119854 : Forces 14 118 13 [1,6,8,0,0,4,0,9,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step153776 : Forces 14 118 14 [1,6,8,12,0,4,0,9,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153777 : Forces 14 118 14 [1,6,8,12,13,4,0,9,10,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step153778 : Forces 14 118 14 [1,6,8,12,0,4,13,9,10,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step153779 : Forces 14 118 14 [1,6,8,12,0,4,0,9,10,11,13,3,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step119855 : Forces 14 118 13 [1,6,8,12,0,4,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step153776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153777⟩, True.intro⟩, step153778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153780 : Forces 14 118 14 [1,6,8,0,12,4,0,9,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153781 : Forces 14 118 14 [1,6,8,13,12,4,0,9,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step186606 : Forces 14 118 19 [1,6,8,0,12,4,13,9,10,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186607 : Forces 14 118 19 [1,6,8,18,12,4,13,9,10,11,0,3,2] [] Required := by
  refine collision 3 5 7 10 30 ?_
  decide +kernel

theorem step186608 : Forces 14 118 19 [1,6,8,0,12,4,13,9,10,11,18,3,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step185999 : Forces 14 118 18 [1,6,8,0,12,4,13,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step186606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183998 : Forces 14 118 17 [1,6,8,0,12,4,13,9,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step185999
  decide +kernel

theorem step178936 : Forces 14 118 16 [1,6,8,0,12,4,13,9,10,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183998
  decide +kernel

theorem step170173 : Forces 14 118 15 [1,6,8,0,12,4,13,9,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178936
  decide +kernel

theorem step153782 : Forces 14 118 14 [1,6,8,0,12,4,13,9,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170173
  decide +kernel

theorem step153783 : Forces 14 118 14 [1,6,8,0,12,4,0,9,10,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119856 : Forces 14 118 13 [1,6,8,0,12,4,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step153780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153781⟩, True.intro⟩, True.intro⟩, step153782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119857 : Forces 14 118 13 [1,6,8,0,0,4,12,9,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119858 : Forces 14 118 13 [1,6,8,0,0,4,0,9,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72775 : Forces 14 118 12 [1,6,8,0,0,4,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step119854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119855⟩, step119856⟩, True.intro⟩, step119857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72776 : Forces 14 118 12 [1,6,8,0,0,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38405 : Forces 14 118 11 [1,6,8,0,0,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72772⟩, step72773⟩, True.intro⟩, step72774⟩, True.intro⟩, True.intro⟩, step72775⟩, step72776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72777 : Forces 14 118 12 [1,6,8,0,0,4,0,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step119859 : Forces 14 118 13 [1,6,8,11,0,4,0,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step119860 : Forces 14 118 13 [1,6,8,11,12,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119861 : Forces 14 118 13 [1,6,8,11,0,4,12,9,0,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step153784 : Forces 14 118 14 [1,6,8,11,0,4,0,9,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153785 : Forces 14 118 14 [1,6,8,11,13,4,0,9,12,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step153786 : Forces 14 118 14 [1,6,8,11,0,4,13,9,12,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step153787 : Forces 14 118 14 [1,6,8,11,0,4,0,9,12,10,13,3,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step119862 : Forces 14 118 13 [1,6,8,11,0,4,0,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step153784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153785⟩, True.intro⟩, step153786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119863 : Forces 14 118 13 [1,6,8,11,0,4,0,9,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72778 : Forces 14 118 12 [1,6,8,11,0,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119860⟩, True.intro⟩, step119861⟩, True.intro⟩, step119862⟩, True.intro⟩, step119863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72779 : Forces 14 118 12 [1,6,8,0,11,4,0,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step72780 : Forces 14 118 12 [1,6,8,0,0,4,11,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step119864 : Forces 14 118 13 [1,6,8,0,0,4,0,9,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step119865 : Forces 14 118 13 [1,6,8,12,0,4,0,9,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step153788 : Forces 14 118 14 [1,6,8,0,12,4,0,9,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153789 : Forces 14 118 14 [1,6,8,13,12,4,0,9,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step186609 : Forces 14 118 19 [1,6,8,0,12,4,13,9,11,10,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186610 : Forces 14 118 19 [1,6,8,18,12,4,13,9,11,10,0,3,2] [] Required := by
  refine collision 3 5 7 10 30 ?_
  decide +kernel

theorem step186611 : Forces 14 118 19 [1,6,8,0,12,4,13,9,11,10,18,3,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step186000 : Forces 14 118 18 [1,6,8,0,12,4,13,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step186609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183999 : Forces 14 118 17 [1,6,8,0,12,4,13,9,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186000
  decide +kernel

theorem step178937 : Forces 14 118 16 [1,6,8,0,12,4,13,9,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183999
  decide +kernel

theorem step170174 : Forces 14 118 15 [1,6,8,0,12,4,13,9,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178937
  decide +kernel

theorem step153790 : Forces 14 118 14 [1,6,8,0,12,4,13,9,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170174
  decide +kernel

theorem step153791 : Forces 14 118 14 [1,6,8,0,12,4,0,9,11,10,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119866 : Forces 14 118 13 [1,6,8,0,12,4,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step153788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153789⟩, True.intro⟩, True.intro⟩, step153790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119867 : Forces 14 118 13 [1,6,8,0,0,4,12,9,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step119868 : Forces 14 118 13 [1,6,8,0,0,4,0,9,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72781 : Forces 14 118 12 [1,6,8,0,0,4,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119865⟩, step119866⟩, True.intro⟩, step119867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72782 : Forces 14 118 12 [1,6,8,0,0,4,0,9,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38406 : Forces 14 118 11 [1,6,8,0,0,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72778⟩, step72779⟩, True.intro⟩, step72780⟩, True.intro⟩, step72781⟩, True.intro⟩, step72782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38407 : Forces 14 118 11 [1,6,8,0,0,4,0,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20701 : Forces 14 118 10 [1,6,8,0,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38402⟩, step38403⟩, True.intro⟩, step38404⟩, True.intro⟩, step38405⟩, step38406⟩, step38407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38408 : Forces 14 118 11 [1,6,8,0,0,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step72783 : Forces 14 118 12 [1,6,8,10,0,4,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step72784 : Forces 14 118 12 [1,6,8,10,11,4,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step72785 : Forces 14 118 12 [1,6,8,10,0,4,11,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step72786 : Forces 14 118 12 [1,6,8,10,0,4,0,11,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step119869 : Forces 14 118 13 [1,6,8,10,0,4,0,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step119870 : Forces 14 118 13 [1,6,8,10,12,4,0,0,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step153792 : Forces 14 118 14 [1,6,8,10,0,4,12,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step153793 : Forces 14 118 14 [1,6,8,10,13,4,12,0,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step153794 : Forces 14 118 14 [1,6,8,10,0,4,12,13,9,11,0,3,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step153795 : Forces 14 118 14 [1,6,8,10,0,4,12,0,9,11,13,3,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step119871 : Forces 14 118 13 [1,6,8,10,0,4,12,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step153792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153793⟩, True.intro⟩, True.intro⟩, step153794⟩, True.intro⟩, True.intro⟩, step153795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153796 : Forces 14 118 14 [1,6,8,10,0,4,0,12,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153797 : Forces 14 118 14 [1,6,8,10,13,4,0,12,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step153798 : Forces 14 118 14 [1,6,8,10,0,4,13,12,9,11,0,3,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step153799 : Forces 14 118 14 [1,6,8,10,0,4,0,12,9,11,13,3,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step119872 : Forces 14 118 13 [1,6,8,10,0,4,0,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step153796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153797⟩, True.intro⟩, step153798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119873 : Forces 14 118 13 [1,6,8,10,0,4,0,0,9,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72787 : Forces 14 118 12 [1,6,8,10,0,4,0,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step119869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119870⟩, True.intro⟩, step119871⟩, step119872⟩, True.intro⟩, True.intro⟩, step119873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72788 : Forces 14 118 12 [1,6,8,10,0,4,0,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38409 : Forces 14 118 11 [1,6,8,10,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72784⟩, True.intro⟩, step72785⟩, step72786⟩, True.intro⟩, step72787⟩, step72788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38410 : Forces 14 118 11 [1,6,8,0,10,4,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step38411 : Forces 14 118 11 [1,6,8,0,0,4,10,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step72789 : Forces 14 118 12 [1,6,8,0,0,4,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step72790 : Forces 14 118 12 [1,6,8,11,0,4,0,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step72791 : Forces 14 118 12 [1,6,8,0,11,4,0,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step72792 : Forces 14 118 12 [1,6,8,0,0,4,11,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step119874 : Forces 14 118 13 [1,6,8,0,0,4,0,10,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step119875 : Forces 14 118 13 [1,6,8,12,0,4,0,10,9,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step153800 : Forces 14 118 14 [1,6,8,0,12,4,0,10,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153801 : Forces 14 118 14 [1,6,8,13,12,4,0,10,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step153802 : Forces 14 118 14 [1,6,8,0,12,4,13,10,9,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step153803 : Forces 14 118 14 [1,6,8,0,12,4,0,10,9,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119876 : Forces 14 118 13 [1,6,8,0,12,4,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step153800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153801⟩, True.intro⟩, True.intro⟩, step153802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153804 : Forces 14 118 14 [1,6,8,0,0,4,12,10,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step186001 : Forces 14 118 18 [1,6,8,13,0,4,12,10,9,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step186002 : Forces 14 118 18 [1,6,8,13,17,4,12,10,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 10 30 ?_
  decide +kernel

theorem step186003 : Forces 14 118 18 [1,6,8,13,0,4,12,10,9,11,17,3,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step184000 : Forces 14 118 17 [1,6,8,13,0,4,12,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step186001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178938 : Forces 14 118 16 [1,6,8,13,0,4,12,10,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184000
  decide +kernel

theorem step170175 : Forces 14 118 15 [1,6,8,13,0,4,12,10,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178938
  decide +kernel

theorem step153805 : Forces 14 118 14 [1,6,8,13,0,4,12,10,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170175
  decide +kernel

theorem step153806 : Forces 14 118 14 [1,6,8,0,13,4,12,10,9,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step153807 : Forces 14 118 14 [1,6,8,0,0,4,12,10,9,11,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step119877 : Forces 14 118 13 [1,6,8,0,0,4,12,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step153804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153805⟩, step153806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119878 : Forces 14 118 13 [1,6,8,0,0,4,0,10,9,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72793 : Forces 14 118 12 [1,6,8,0,0,4,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step119874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119875⟩, step119876⟩, True.intro⟩, step119877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72794 : Forces 14 118 12 [1,6,8,0,0,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38412 : Forces 14 118 11 [1,6,8,0,0,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72790⟩, step72791⟩, True.intro⟩, step72792⟩, True.intro⟩, True.intro⟩, step72793⟩, step72794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72795 : Forces 14 118 12 [1,6,8,0,0,4,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step72796 : Forces 14 118 12 [1,6,8,11,0,4,0,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step72797 : Forces 14 118 12 [1,6,8,0,11,4,0,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step72798 : Forces 14 118 12 [1,6,8,0,0,4,11,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step119879 : Forces 14 118 13 [1,6,8,0,0,4,0,11,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step119880 : Forces 14 118 13 [1,6,8,12,0,4,0,11,9,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step153808 : Forces 14 118 14 [1,6,8,0,12,4,0,11,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153809 : Forces 14 118 14 [1,6,8,13,12,4,0,11,9,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step153810 : Forces 14 118 14 [1,6,8,0,12,4,13,11,9,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step153811 : Forces 14 118 14 [1,6,8,0,12,4,0,11,9,10,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119881 : Forces 14 118 13 [1,6,8,0,12,4,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step153808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153809⟩, True.intro⟩, True.intro⟩, step153810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153812 : Forces 14 118 14 [1,6,8,0,0,4,12,11,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step153813 : Forces 14 118 14 [1,6,8,13,0,4,12,11,9,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step153814 : Forces 14 118 14 [1,6,8,0,13,4,12,11,9,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step153815 : Forces 14 118 14 [1,6,8,0,0,4,12,11,9,10,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step119882 : Forces 14 118 13 [1,6,8,0,0,4,12,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step153812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153813⟩, step153814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119883 : Forces 14 118 13 [1,6,8,0,0,4,0,11,9,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72799 : Forces 14 118 12 [1,6,8,0,0,4,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step119879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119880⟩, step119881⟩, True.intro⟩, step119882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72800 : Forces 14 118 12 [1,6,8,0,0,4,0,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38413 : Forces 14 118 11 [1,6,8,0,0,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step72795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72796⟩, step72797⟩, True.intro⟩, step72798⟩, step72799⟩, True.intro⟩, True.intro⟩, step72800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38414 : Forces 14 118 11 [1,6,8,0,0,4,0,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20702 : Forces 14 118 10 [1,6,8,0,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38409⟩, step38410⟩, True.intro⟩, step38411⟩, step38412⟩, True.intro⟩, step38413⟩, step38414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38415 : Forces 14 118 11 [1,6,8,0,0,4,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step72801 : Forces 14 118 12 [1,6,8,10,0,4,0,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea9273111ca40c51852882942),(2,p 0xd9ab51555320e61e3148),(2,p 0x6ad64d3447398314a)] ?_
  decide +kernel

theorem step72802 : Forces 14 118 12 [1,6,8,10,11,4,0,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step72803 : Forces 14 118 12 [1,6,8,10,0,4,11,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step72804 : Forces 14 118 12 [1,6,8,10,0,4,0,11,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step119884 : Forces 14 118 13 [1,6,8,10,0,4,0,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step119885 : Forces 14 118 13 [1,6,8,10,12,4,0,0,11,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step153816 : Forces 14 118 14 [1,6,8,10,0,4,12,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step153817 : Forces 14 118 14 [1,6,8,10,13,4,12,0,11,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step153818 : Forces 14 118 14 [1,6,8,10,0,4,12,13,11,9,0,3,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step153819 : Forces 14 118 14 [1,6,8,10,0,4,12,0,11,9,13,3,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step119886 : Forces 14 118 13 [1,6,8,10,0,4,12,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step153816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153817⟩, True.intro⟩, True.intro⟩, step153818⟩, True.intro⟩, True.intro⟩, step153819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153820 : Forces 14 118 14 [1,6,8,10,0,4,0,12,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153821 : Forces 14 118 14 [1,6,8,10,13,4,0,12,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step153822 : Forces 14 118 14 [1,6,8,10,0,4,13,12,11,9,0,3,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step153823 : Forces 14 118 14 [1,6,8,10,0,4,0,12,11,9,13,3,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step119887 : Forces 14 118 13 [1,6,8,10,0,4,0,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step153820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153821⟩, True.intro⟩, step153822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119888 : Forces 14 118 13 [1,6,8,10,0,4,0,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72805 : Forces 14 118 12 [1,6,8,10,0,4,0,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step119884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119885⟩, True.intro⟩, step119886⟩, step119887⟩, True.intro⟩, True.intro⟩, step119888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72806 : Forces 14 118 12 [1,6,8,10,0,4,0,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38416 : Forces 14 118 11 [1,6,8,10,0,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72802⟩, True.intro⟩, step72803⟩, step72804⟩, step72805⟩, True.intro⟩, step72806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38417 : Forces 14 118 11 [1,6,8,0,10,4,0,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step38418 : Forces 14 118 11 [1,6,8,0,0,4,10,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step72807 : Forces 14 118 12 [1,6,8,0,0,4,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step119889 : Forces 14 118 13 [1,6,8,11,0,4,0,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step119890 : Forces 14 118 13 [1,6,8,11,12,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119891 : Forces 14 118 13 [1,6,8,11,0,4,12,10,0,9,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step153824 : Forces 14 118 14 [1,6,8,11,0,4,0,10,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153825 : Forces 14 118 14 [1,6,8,11,13,4,0,10,12,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step184001 : Forces 14 118 17 [1,6,8,11,0,4,13,10,12,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step184002 : Forces 14 118 17 [1,6,8,11,16,4,13,10,12,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step184003 : Forces 14 118 17 [1,6,8,11,0,4,13,10,12,9,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step178939 : Forces 14 118 16 [1,6,8,11,0,4,13,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step184001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170176 : Forces 14 118 15 [1,6,8,11,0,4,13,10,12,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178939
  decide +kernel

theorem step153826 : Forces 14 118 14 [1,6,8,11,0,4,13,10,12,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170176
  decide +kernel

theorem step153827 : Forces 14 118 14 [1,6,8,11,0,4,0,10,12,9,13,3,2] [] Required := by
  refine collision 1 4 9 12 25 ?_
  decide +kernel

theorem step119892 : Forces 14 118 13 [1,6,8,11,0,4,0,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step153824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153825⟩, True.intro⟩, step153826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119893 : Forces 14 118 13 [1,6,8,11,0,4,0,10,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72808 : Forces 14 118 12 [1,6,8,11,0,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119890⟩, True.intro⟩, step119891⟩, True.intro⟩, step119892⟩, True.intro⟩, step119893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72809 : Forces 14 118 12 [1,6,8,0,11,4,0,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step72810 : Forces 14 118 12 [1,6,8,0,0,4,11,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step119894 : Forces 14 118 13 [1,6,8,0,0,4,0,10,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step119895 : Forces 14 118 13 [1,6,8,12,0,4,0,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step153828 : Forces 14 118 14 [1,6,8,0,12,4,0,10,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153829 : Forces 14 118 14 [1,6,8,13,12,4,0,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186612 : Forces 14 118 19 [1,6,8,0,12,4,13,10,11,9,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186613 : Forces 14 118 19 [1,6,8,18,12,4,13,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 10 30 ?_
  decide +kernel

theorem step186614 : Forces 14 118 19 [1,6,8,0,12,4,13,10,11,9,18,3,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step186004 : Forces 14 118 18 [1,6,8,0,12,4,13,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step186612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184004 : Forces 14 118 17 [1,6,8,0,12,4,13,10,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186004
  decide +kernel

theorem step178940 : Forces 14 118 16 [1,6,8,0,12,4,13,10,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step184004
  decide +kernel

theorem step170177 : Forces 14 118 15 [1,6,8,0,12,4,13,10,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178940
  decide +kernel

theorem step153830 : Forces 14 118 14 [1,6,8,0,12,4,13,10,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170177
  decide +kernel

theorem step153831 : Forces 14 118 14 [1,6,8,0,12,4,0,10,11,9,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119896 : Forces 14 118 13 [1,6,8,0,12,4,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step153828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153829⟩, True.intro⟩, True.intro⟩, step153830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153832 : Forces 14 118 14 [1,6,8,0,0,4,12,10,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step153833 : Forces 14 118 14 [1,6,8,13,0,4,12,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186615 : Forces 14 118 19 [1,6,8,0,13,4,12,10,11,9,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186616 : Forces 14 118 19 [1,6,8,18,13,4,12,10,11,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step186617 : Forces 14 118 19 [1,6,8,0,13,4,12,10,11,9,18,3,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step186005 : Forces 14 118 18 [1,6,8,0,13,4,12,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step186615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184005 : Forces 14 118 17 [1,6,8,0,13,4,12,10,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186005
  decide +kernel

theorem step178941 : Forces 14 118 16 [1,6,8,0,13,4,12,10,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184005
  decide +kernel

theorem step170178 : Forces 14 118 15 [1,6,8,0,13,4,12,10,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178941
  decide +kernel

theorem step153834 : Forces 14 118 14 [1,6,8,0,13,4,12,10,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170178
  decide +kernel

theorem step153835 : Forces 14 118 14 [1,6,8,0,0,4,12,10,11,9,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step119897 : Forces 14 118 13 [1,6,8,0,0,4,12,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step153832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153833⟩, step153834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119898 : Forces 14 118 13 [1,6,8,0,0,4,0,10,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72811 : Forces 14 118 12 [1,6,8,0,0,4,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step119894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119895⟩, step119896⟩, True.intro⟩, step119897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72812 : Forces 14 118 12 [1,6,8,0,0,4,0,10,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38419 : Forces 14 118 11 [1,6,8,0,0,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72808⟩, step72809⟩, True.intro⟩, step72810⟩, True.intro⟩, step72811⟩, True.intro⟩, step72812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72813 : Forces 14 118 12 [1,6,8,0,0,4,0,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step72814 : Forces 14 118 12 [1,6,8,11,0,4,0,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step72815 : Forces 14 118 12 [1,6,8,0,11,4,0,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step72816 : Forces 14 118 12 [1,6,8,0,0,4,11,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step119899 : Forces 14 118 13 [1,6,8,0,0,4,0,11,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step153836 : Forces 14 118 14 [1,6,8,12,0,4,0,11,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153837 : Forces 14 118 14 [1,6,8,12,13,4,0,11,10,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step184006 : Forces 14 118 17 [1,6,8,12,0,4,13,11,10,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step184007 : Forces 14 118 17 [1,6,8,12,16,4,13,11,10,9,0,3,2] [] Required := by
  refine collision 0 5 6 10 43 ?_
  decide +kernel

theorem step184008 : Forces 14 118 17 [1,6,8,12,0,4,13,11,10,9,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178942 : Forces 14 118 16 [1,6,8,12,0,4,13,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step184006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170179 : Forces 14 118 15 [1,6,8,12,0,4,13,11,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178942
  decide +kernel

theorem step153838 : Forces 14 118 14 [1,6,8,12,0,4,13,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170179
  decide +kernel

theorem step153839 : Forces 14 118 14 [1,6,8,12,0,4,0,11,10,9,13,3,2] [] Required := by
  refine collision 0 4 9 13 27 ?_
  decide +kernel

theorem step119900 : Forces 14 118 13 [1,6,8,12,0,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step153836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153837⟩, True.intro⟩, step153838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153840 : Forces 14 118 14 [1,6,8,0,12,4,0,11,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153841 : Forces 14 118 14 [1,6,8,13,12,4,0,11,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186618 : Forces 14 118 19 [1,6,8,0,12,4,13,11,10,9,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186619 : Forces 14 118 19 [1,6,8,18,12,4,13,11,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 10 30 ?_
  decide +kernel

theorem step186620 : Forces 14 118 19 [1,6,8,0,12,4,13,11,10,9,18,3,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step186006 : Forces 14 118 18 [1,6,8,0,12,4,13,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step186618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184009 : Forces 14 118 17 [1,6,8,0,12,4,13,11,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186006
  decide +kernel

theorem step178943 : Forces 14 118 16 [1,6,8,0,12,4,13,11,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step184009
  decide +kernel

theorem step170180 : Forces 14 118 15 [1,6,8,0,12,4,13,11,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178943
  decide +kernel

theorem step153842 : Forces 14 118 14 [1,6,8,0,12,4,13,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170180
  decide +kernel

theorem step153843 : Forces 14 118 14 [1,6,8,0,12,4,0,11,10,9,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119901 : Forces 14 118 13 [1,6,8,0,12,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step153840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153841⟩, True.intro⟩, True.intro⟩, step153842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153844 : Forces 14 118 14 [1,6,8,0,0,4,12,11,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step153845 : Forces 14 118 14 [1,6,8,13,0,4,12,11,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step186621 : Forces 14 118 19 [1,6,8,0,13,4,12,11,10,9,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186622 : Forces 14 118 19 [1,6,8,18,13,4,12,11,10,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step186623 : Forces 14 118 19 [1,6,8,0,13,4,12,11,10,9,18,3,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step186007 : Forces 14 118 18 [1,6,8,0,13,4,12,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step186621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184010 : Forces 14 118 17 [1,6,8,0,13,4,12,11,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186007
  decide +kernel

theorem step178944 : Forces 14 118 16 [1,6,8,0,13,4,12,11,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184010
  decide +kernel

theorem step170181 : Forces 14 118 15 [1,6,8,0,13,4,12,11,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178944
  decide +kernel

theorem step153846 : Forces 14 118 14 [1,6,8,0,13,4,12,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170181
  decide +kernel

theorem step153847 : Forces 14 118 14 [1,6,8,0,0,4,12,11,10,9,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step119902 : Forces 14 118 13 [1,6,8,0,0,4,12,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step153844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153845⟩, step153846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119903 : Forces 14 118 13 [1,6,8,0,0,4,0,11,10,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72817 : Forces 14 118 12 [1,6,8,0,0,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step119899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119900⟩, step119901⟩, True.intro⟩, step119902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72818 : Forces 14 118 12 [1,6,8,0,0,4,0,0,10,9,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38420 : Forces 14 118 11 [1,6,8,0,0,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step72813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72814⟩, step72815⟩, True.intro⟩, step72816⟩, step72817⟩, True.intro⟩, True.intro⟩, step72818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38421 : Forces 14 118 11 [1,6,8,0,0,4,0,0,0,9,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20703 : Forces 14 118 10 [1,6,8,0,0,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38416⟩, step38417⟩, True.intro⟩, step38418⟩, step38419⟩, step38420⟩, True.intro⟩, step38421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20704 : Forces 14 118 10 [1,6,8,0,0,4,0,0,0,0,9,3,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step20705 : Forces 14 118 10 [1,6,0,8,0,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step20706 : Forces 14 118 10 [1,6,9,8,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xdb6daaa9273111ca40c51862883142),(3,p 0x1b5d54d120e61a2948),(1,p 0x1b5d54d11ce61a2948),(1,p 0xaa64210),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step20707 : Forces 14 118 10 [1,6,0,8,9,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0xdb6db6a92730939441c834618830c2),(417,p 0xdb6daea92730839441c834618830c2),(208,p 0xdb6dae992730839441c834618830c2),(417,p 0x36aa689e39cc)] ?_
  decide +kernel

end Pure14L118
