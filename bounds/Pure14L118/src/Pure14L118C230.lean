import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28124 : Forces 14 118 11 [1,3,0,7,0,5,0,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step28125 : Forces 14 118 11 [1,3,10,7,0,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 9996 [(508,p 0x6db35492ea9473111ca40c51862883142),(678,p 0x36b94a493447398314a),(170,p 0x36a94a493447398314a),(169,p 0x32a94a493447398314a),(509,p 0x32a94a4933c7398314a),(169,p 0xc94a5133c7398314a)] ?_
  decide +kernel

theorem step28126 : Forces 14 118 11 [1,3,0,7,10,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x6db35492ea92730939441c834618830c2),(312,p 0x6db35492ea92730839439c834518828c2),(313,p 0x6db35492e992730839439c834518828c2),(312,p 0xb5ac4210)] ?_
  decide +kernel

theorem step51789 : Forces 14 118 12 [1,3,0,7,0,5,10,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51790 : Forces 14 118 12 [1,3,11,7,0,5,10,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step51791 : Forces 14 118 12 [1,3,0,7,11,5,10,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step90809 : Forces 14 118 13 [1,3,0,7,0,5,10,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step90810 : Forces 14 118 13 [1,3,12,7,0,5,10,11,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step90811 : Forces 14 118 13 [1,3,0,7,12,5,10,11,9,0,0,6,2] [] Required := by
  refine priced 9997 [(278,p 0x6db35491aa40a51c528c34618830c2),(555,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step90812 : Forces 14 118 13 [1,3,0,7,0,5,10,11,9,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step90813 : Forces 14 118 13 [1,3,0,7,0,5,10,11,9,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step51792 : Forces 14 118 12 [1,3,0,7,0,5,10,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step90809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90810⟩, True.intro⟩, step90811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90812⟩, step90813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90814 : Forces 14 118 13 [1,3,0,7,0,5,10,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90815 : Forces 14 118 13 [1,3,12,7,0,5,10,0,9,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step90816 : Forces 14 118 13 [1,3,0,7,12,5,10,0,9,11,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab4972907148309414420834618830c2),(454,p 0xd9ab50d5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step134838 : Forces 14 118 14 [1,3,0,7,0,5,10,12,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134839 : Forces 14 118 14 [1,3,13,7,0,5,10,12,9,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step134840 : Forces 14 118 14 [1,3,0,7,13,5,10,12,9,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step134841 : Forces 14 118 14 [1,3,0,7,0,5,10,12,9,11,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step90817 : Forces 14 118 13 [1,3,0,7,0,5,10,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step134838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134839⟩, True.intro⟩, step134840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90818 : Forces 14 118 13 [1,3,0,7,0,5,10,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step51793 : Forces 14 118 12 [1,3,0,7,0,5,10,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step90814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90815⟩, True.intro⟩, step90816⟩, True.intro⟩, True.intro⟩, step90817⟩, True.intro⟩, True.intro⟩, step90818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90819 : Forces 14 118 13 [1,3,0,7,0,5,10,0,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90820 : Forces 14 118 13 [1,3,12,7,0,5,10,0,9,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step90821 : Forces 14 118 13 [1,3,0,7,12,5,10,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step134842 : Forces 14 118 14 [1,3,0,7,0,5,10,12,9,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134843 : Forces 14 118 14 [1,3,13,7,0,5,10,12,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step161748 : Forces 14 118 15 [1,3,0,7,13,5,10,12,9,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step161749 : Forces 14 118 15 [1,3,14,7,13,5,10,12,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161750 : Forces 14 118 15 [1,3,0,7,13,5,10,12,9,14,11,6,2] [] Required := by
  refine collision 6 9 9 12 31 ?_
  decide +kernel

theorem step134844 : Forces 14 118 14 [1,3,0,7,13,5,10,12,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step161748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134845 : Forces 14 118 14 [1,3,0,7,0,5,10,12,9,13,11,6,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step90822 : Forces 14 118 13 [1,3,0,7,0,5,10,12,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step134842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134843⟩, True.intro⟩, step134844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90823 : Forces 14 118 13 [1,3,0,7,0,5,10,0,9,12,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51794 : Forces 14 118 12 [1,3,0,7,0,5,10,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step90819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90820⟩, True.intro⟩, step90821⟩, True.intro⟩, True.intro⟩, step90822⟩, True.intro⟩, step90823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28127 : Forces 14 118 11 [1,3,0,7,0,5,10,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step51789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51790⟩, True.intro⟩, step51791⟩, True.intro⟩, True.intro⟩, step51792⟩, True.intro⟩, step51793⟩, step51794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51795 : Forces 14 118 12 [1,3,0,7,0,5,0,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step51796 : Forces 14 118 12 [1,3,11,7,0,5,0,10,9,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x36d9aa48b520a9473111ca40c51862883142),(217,p 0x6d7294914a41324e61a3148),(870,p 0x6d7294914a4111ce61a2948),(435,p 0x365294447398314a)] ?_
  decide +kernel

theorem step51797 : Forces 14 118 12 [1,3,0,7,11,5,0,10,9,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step90824 : Forces 14 118 13 [1,3,0,7,0,5,11,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step90825 : Forces 14 118 13 [1,3,12,7,0,5,11,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step90826 : Forces 14 118 13 [1,3,0,7,12,5,11,10,9,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step90827 : Forces 14 118 13 [1,3,0,7,0,5,11,10,9,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step134846 : Forces 14 118 14 [1,3,0,7,0,5,11,10,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134847 : Forces 14 118 14 [1,3,13,7,0,5,11,10,9,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step134848 : Forces 14 118 14 [1,3,0,7,13,5,11,10,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step134849 : Forces 14 118 14 [1,3,0,7,0,5,11,10,9,13,12,6,2] [] Required := by
  refine priced 9996 [(333,p 0x26414834618830c2),(1000,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step90828 : Forces 14 118 13 [1,3,0,7,0,5,11,10,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step134846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134847⟩, True.intro⟩, step134848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51798 : Forces 14 118 12 [1,3,0,7,0,5,11,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step90824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90825⟩, True.intro⟩, step90826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90827⟩, step90828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90829 : Forces 14 118 13 [1,3,0,7,0,5,0,10,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step90830 : Forces 14 118 13 [1,3,12,7,0,5,0,10,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step90831 : Forces 14 118 13 [1,3,0,7,12,5,0,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step134850 : Forces 14 118 14 [1,3,0,7,0,5,12,10,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134851 : Forces 14 118 14 [1,3,13,7,0,5,12,10,9,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step134852 : Forces 14 118 14 [1,3,0,7,13,5,12,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step134853 : Forces 14 118 14 [1,3,0,7,0,5,12,10,9,11,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step90832 : Forces 14 118 13 [1,3,0,7,0,5,12,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step134850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134851⟩, True.intro⟩, step134852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90833 : Forces 14 118 13 [1,3,0,7,0,5,0,10,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step51799 : Forces 14 118 12 [1,3,0,7,0,5,0,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step90829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90830⟩, True.intro⟩, step90831⟩, True.intro⟩, step90832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51800 : Forces 14 118 12 [1,3,0,7,0,5,0,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step28128 : Forces 14 118 11 [1,3,0,7,0,5,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step51795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51796⟩, True.intro⟩, step51797⟩, True.intro⟩, step51798⟩, True.intro⟩, True.intro⟩, step51799⟩, step51800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51801 : Forces 14 118 12 [1,3,0,7,0,5,0,0,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step51802 : Forces 14 118 12 [1,3,11,7,0,5,0,0,9,10,0,6,2] [] Required := by
  refine priced 10002 [(244,p 0x366ad435692ea9473111ca40c51862883142),(244,p 0x366ad435692a992730f1ca40c51862883142),(244,p 0x365ad455120e61a3148),(1463,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step51803 : Forces 14 118 12 [1,3,0,7,11,5,0,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step90834 : Forces 14 118 13 [1,3,0,7,0,5,11,0,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90835 : Forces 14 118 13 [1,3,12,7,0,5,11,0,9,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step90836 : Forces 14 118 13 [1,3,0,7,12,5,11,0,9,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step134854 : Forces 14 118 14 [1,3,0,7,0,5,11,12,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134855 : Forces 14 118 14 [1,3,13,7,0,5,11,12,9,10,0,6,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step134856 : Forces 14 118 14 [1,3,0,7,13,5,11,12,9,10,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0xd9ab50d5a46ad03c618830c2),(214,p 0x6cd5a86ad234518828c2),(171,p 0x6cd5a86ad22c418820c2)] ?_
  decide +kernel

theorem step134857 : Forces 14 118 14 [1,3,0,7,0,5,11,12,9,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step90837 : Forces 14 118 13 [1,3,0,7,0,5,11,12,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step134854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134855⟩, True.intro⟩, step134856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90838 : Forces 14 118 13 [1,3,0,7,0,5,11,0,9,10,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51804 : Forces 14 118 12 [1,3,0,7,0,5,11,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step90834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90835⟩, True.intro⟩, step90836⟩, True.intro⟩, True.intro⟩, step90837⟩, True.intro⟩, True.intro⟩, step90838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90839 : Forces 14 118 13 [1,3,0,7,0,5,0,11,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step90840 : Forces 14 118 13 [1,3,12,7,0,5,0,11,9,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step90841 : Forces 14 118 13 [1,3,0,7,12,5,0,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step134858 : Forces 14 118 14 [1,3,0,7,0,5,12,11,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134859 : Forces 14 118 14 [1,3,13,7,0,5,12,11,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step134860 : Forces 14 118 14 [1,3,0,7,13,5,12,11,9,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step134861 : Forces 14 118 14 [1,3,0,7,0,5,12,11,9,10,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step90842 : Forces 14 118 13 [1,3,0,7,0,5,12,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step134858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134859⟩, True.intro⟩, step134860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90843 : Forces 14 118 13 [1,3,0,7,0,5,0,11,9,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step51805 : Forces 14 118 12 [1,3,0,7,0,5,0,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step90839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90840⟩, True.intro⟩, step90841⟩, True.intro⟩, step90842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51806 : Forces 14 118 12 [1,3,0,7,0,5,0,0,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28129 : Forces 14 118 11 [1,3,0,7,0,5,0,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step51801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51802⟩, True.intro⟩, step51803⟩, True.intro⟩, step51804⟩, step51805⟩, True.intro⟩, True.intro⟩, step51806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51807 : Forces 14 118 12 [1,3,0,7,0,5,0,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step51808 : Forces 14 118 12 [1,3,11,7,0,5,0,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step51809 : Forces 14 118 12 [1,3,0,7,11,5,0,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step51810 : Forces 14 118 12 [1,3,0,7,0,5,11,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step90844 : Forces 14 118 13 [1,3,0,7,0,5,0,11,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90845 : Forces 14 118 13 [1,3,12,7,0,5,0,11,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step90846 : Forces 14 118 13 [1,3,0,7,12,5,0,11,9,0,10,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step134862 : Forces 14 118 14 [1,3,0,7,0,5,12,11,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134863 : Forces 14 118 14 [1,3,13,7,0,5,12,11,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134864 : Forces 14 118 14 [1,3,0,7,13,5,12,11,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step134865 : Forces 14 118 14 [1,3,0,7,0,5,12,11,9,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step90847 : Forces 14 118 13 [1,3,0,7,0,5,12,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step134862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134863⟩, True.intro⟩, step134864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90848 : Forces 14 118 13 [1,3,0,7,0,5,0,11,9,12,10,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51811 : Forces 14 118 12 [1,3,0,7,0,5,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step90844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90845⟩, True.intro⟩, step90846⟩, True.intro⟩, step90847⟩, True.intro⟩, True.intro⟩, step90848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51812 : Forces 14 118 12 [1,3,0,7,0,5,0,0,9,11,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step28130 : Forces 14 118 11 [1,3,0,7,0,5,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step51807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51808⟩, True.intro⟩, step51809⟩, True.intro⟩, step51810⟩, step51811⟩, True.intro⟩, step51812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14917 : Forces 14 118 10 [1,3,0,7,0,5,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step28124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28125⟩, True.intro⟩, step28126⟩, True.intro⟩, step28127⟩, step28128⟩, True.intro⟩, step28129⟩, step28130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28131 : Forces 14 118 11 [1,3,0,7,0,5,0,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step28132 : Forces 14 118 11 [1,3,10,7,0,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a2aaa641cc3c62902946),(1,p 0xd9ab51555320e61e3148),(1,p 0xd96b5154d11ce61a3148),(1,p 0x1344739c294a)] ?_
  decide +kernel

theorem step28133 : Forces 14 118 11 [1,3,0,7,10,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8daea92730839441c834618830c2),(454,p 0x6cd5a8daea92730839439c834518828c2),(455,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step51813 : Forces 14 118 12 [1,3,0,7,0,5,10,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51814 : Forces 14 118 12 [1,3,11,7,0,5,10,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step51815 : Forces 14 118 12 [1,3,0,7,11,5,10,0,0,9,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46d72907148308414420834618830c2),(769,p 0x1b356a32a928388418420a2c418820c2)] ?_
  decide +kernel

theorem step90849 : Forces 14 118 13 [1,3,0,7,0,5,10,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90850 : Forces 14 118 13 [1,3,12,7,0,5,10,11,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step90851 : Forces 14 118 13 [1,3,0,7,12,5,10,11,0,9,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ab51b2d2814938a4984a4a34618830c2),(555,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step90852 : Forces 14 118 13 [1,3,0,7,0,5,10,11,12,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step90853 : Forces 14 118 13 [1,3,0,7,0,5,10,11,0,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step51816 : Forces 14 118 12 [1,3,0,7,0,5,10,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step90849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90850⟩, True.intro⟩, step90851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90852⟩, True.intro⟩, step90853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90854 : Forces 14 118 13 [1,3,0,7,0,5,10,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90855 : Forces 14 118 13 [1,3,12,7,0,5,10,0,11,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step90856 : Forces 14 118 13 [1,3,0,7,12,5,10,0,11,9,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab4972907148309414420834618830c2),(454,p 0xd9ab50d5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step134866 : Forces 14 118 14 [1,3,0,7,0,5,10,12,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134867 : Forces 14 118 14 [1,3,13,7,0,5,10,12,11,9,0,6,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step134868 : Forces 14 118 14 [1,3,0,7,13,5,10,12,11,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step134869 : Forces 14 118 14 [1,3,0,7,0,5,10,12,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step90857 : Forces 14 118 13 [1,3,0,7,0,5,10,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step134866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134867⟩, True.intro⟩, step134868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90858 : Forces 14 118 13 [1,3,0,7,0,5,10,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step51817 : Forces 14 118 12 [1,3,0,7,0,5,10,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step90854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90855⟩, True.intro⟩, step90856⟩, True.intro⟩, True.intro⟩, step90857⟩, True.intro⟩, True.intro⟩, step90858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51818 : Forces 14 118 12 [1,3,0,7,0,5,10,0,0,9,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step28134 : Forces 14 118 11 [1,3,0,7,0,5,10,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step51813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51814⟩, True.intro⟩, step51815⟩, True.intro⟩, True.intro⟩, step51816⟩, step51817⟩, True.intro⟩, step51818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51819 : Forces 14 118 12 [1,3,0,7,0,5,0,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51820 : Forces 14 118 12 [1,3,11,7,0,5,0,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0a9473111ca40c51862883142),(357,p 0xd9ab51529282241cc3c62902946),(1072,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step51821 : Forces 14 118 12 [1,3,0,7,11,5,0,10,0,9,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step90859 : Forces 14 118 13 [1,3,0,7,0,5,11,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90860 : Forces 14 118 13 [1,3,12,7,0,5,11,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step90861 : Forces 14 118 13 [1,3,0,7,12,5,11,10,0,9,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ab51b2d2814938a4984a4a34618830c2),(555,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step90862 : Forces 14 118 13 [1,3,0,7,0,5,11,10,12,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step90863 : Forces 14 118 13 [1,3,0,7,0,5,11,10,0,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step51822 : Forces 14 118 12 [1,3,0,7,0,5,11,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step90859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90860⟩, True.intro⟩, step90861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90862⟩, True.intro⟩, step90863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90864 : Forces 14 118 13 [1,3,0,7,0,5,0,10,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step90865 : Forces 14 118 13 [1,3,12,7,0,5,0,10,11,9,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51120e61a3148)] ?_
  decide +kernel

theorem step90866 : Forces 14 118 13 [1,3,0,7,12,5,0,10,11,9,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0x1b356a1ab48d5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step134870 : Forces 14 118 14 [1,3,0,7,0,5,12,10,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134871 : Forces 14 118 14 [1,3,13,7,0,5,12,10,11,9,0,6,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step134872 : Forces 14 118 14 [1,3,0,7,13,5,12,10,11,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step134873 : Forces 14 118 14 [1,3,0,7,0,5,12,10,11,9,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step90867 : Forces 14 118 13 [1,3,0,7,0,5,12,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step134870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134871⟩, True.intro⟩, step134872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90868 : Forces 14 118 13 [1,3,0,7,0,5,0,10,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step51823 : Forces 14 118 12 [1,3,0,7,0,5,0,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step90864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90865⟩, True.intro⟩, step90866⟩, True.intro⟩, step90867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51824 : Forces 14 118 12 [1,3,0,7,0,5,0,10,0,9,11,6,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941528e622414834618830c2),(555,p 0xb94941320e61e394824418820c2),(556,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step28135 : Forces 14 118 11 [1,3,0,7,0,5,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step51819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51820⟩, True.intro⟩, step51821⟩, True.intro⟩, step51822⟩, True.intro⟩, step51823⟩, True.intro⟩, step51824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51825 : Forces 14 118 12 [1,3,0,7,0,5,0,0,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step51826 : Forces 14 118 12 [1,3,11,7,0,5,0,0,10,9,0,6,2] [] Required := by
  refine priced 9998 [(270,p 0x366ad435692aa9473111ca40c51862883142),(811,p 0x365ad455120e61a3148),(1081,p 0x365ad44d11ce61a2948)] ?_
  decide +kernel

theorem step51827 : Forces 14 118 12 [1,3,0,7,11,5,0,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step90869 : Forces 14 118 13 [1,3,0,7,0,5,11,0,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90870 : Forces 14 118 13 [1,3,12,7,0,5,11,0,10,9,0,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step90871 : Forces 14 118 13 [1,3,0,7,12,5,11,0,10,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step134874 : Forces 14 118 14 [1,3,0,7,0,5,11,12,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134875 : Forces 14 118 14 [1,3,13,7,0,5,11,12,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step134876 : Forces 14 118 14 [1,3,0,7,13,5,11,12,10,9,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0xd9ab50d5a46ad03c618830c2),(214,p 0x6cd5a86ad234518828c2),(171,p 0x6cd5a86ad22c418820c2)] ?_
  decide +kernel

theorem step134877 : Forces 14 118 14 [1,3,0,7,0,5,11,12,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step90872 : Forces 14 118 13 [1,3,0,7,0,5,11,12,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step134874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134875⟩, True.intro⟩, step134876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90873 : Forces 14 118 13 [1,3,0,7,0,5,11,0,10,9,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51828 : Forces 14 118 12 [1,3,0,7,0,5,11,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step90869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90870⟩, True.intro⟩, step90871⟩, True.intro⟩, True.intro⟩, step90872⟩, True.intro⟩, True.intro⟩, step90873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90874 : Forces 14 118 13 [1,3,0,7,0,5,0,11,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step90875 : Forces 14 118 13 [1,3,12,7,0,5,0,11,10,9,0,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step90876 : Forces 14 118 13 [1,3,0,7,12,5,0,11,10,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step134878 : Forces 14 118 14 [1,3,0,7,0,5,12,11,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134879 : Forces 14 118 14 [1,3,13,7,0,5,12,11,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step134880 : Forces 14 118 14 [1,3,0,7,13,5,12,11,10,9,0,6,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step134881 : Forces 14 118 14 [1,3,0,7,0,5,12,11,10,9,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step90877 : Forces 14 118 13 [1,3,0,7,0,5,12,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step134878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134879⟩, True.intro⟩, step134880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90878 : Forces 14 118 13 [1,3,0,7,0,5,0,11,10,9,12,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step51829 : Forces 14 118 12 [1,3,0,7,0,5,0,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step90874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90875⟩, True.intro⟩, step90876⟩, True.intro⟩, step90877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51830 : Forces 14 118 12 [1,3,0,7,0,5,0,0,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28136 : Forces 14 118 11 [1,3,0,7,0,5,0,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step51825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51826⟩, True.intro⟩, step51827⟩, True.intro⟩, step51828⟩, step51829⟩, True.intro⟩, True.intro⟩, step51830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28137 : Forces 14 118 11 [1,3,0,7,0,5,0,0,0,9,10,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1755120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step14918 : Forces 14 118 10 [1,3,0,7,0,5,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28132⟩, True.intro⟩, step28133⟩, True.intro⟩, step28134⟩, step28135⟩, step28136⟩, True.intro⟩, step28137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28138 : Forces 14 118 11 [1,3,0,7,0,5,0,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step28139 : Forces 14 118 11 [1,3,10,7,0,5,0,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step28140 : Forces 14 118 11 [1,3,0,7,10,5,0,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step28141 : Forces 14 118 11 [1,3,0,7,0,5,10,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step51831 : Forces 14 118 12 [1,3,0,7,0,5,0,10,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51832 : Forces 14 118 12 [1,3,11,7,0,5,0,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step90879 : Forces 14 118 13 [1,3,0,7,11,5,0,10,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step90880 : Forces 14 118 13 [1,3,12,7,11,5,0,10,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90881 : Forces 14 118 13 [1,3,0,7,11,5,12,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90882 : Forces 14 118 13 [1,3,0,7,11,5,0,10,12,0,9,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step134882 : Forces 14 118 14 [1,3,0,7,11,5,0,10,0,12,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step134883 : Forces 14 118 14 [1,3,13,7,11,5,0,10,0,12,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134884 : Forces 14 118 14 [1,3,0,7,11,5,13,10,0,12,9,6,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step134885 : Forces 14 118 14 [1,3,0,7,11,5,0,10,13,12,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step90883 : Forces 14 118 13 [1,3,0,7,11,5,0,10,0,12,9,6,2] [] Required := by
  refine splitGap ?_ step134882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134884⟩, True.intro⟩, step134885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51833 : Forces 14 118 12 [1,3,0,7,11,5,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step90879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90881⟩, True.intro⟩, step90882⟩, step90883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90884 : Forces 14 118 13 [1,3,0,7,0,5,11,10,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90885 : Forces 14 118 13 [1,3,12,7,0,5,11,10,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90886 : Forces 14 118 13 [1,3,0,7,12,5,11,10,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step134886 : Forces 14 118 14 [1,3,0,7,0,5,11,10,12,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134887 : Forces 14 118 14 [1,3,13,7,0,5,11,10,12,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step161751 : Forces 14 118 15 [1,3,0,7,13,5,11,10,12,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step161752 : Forces 14 118 15 [1,3,14,7,13,5,11,10,12,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161753 : Forces 14 118 15 [1,3,0,7,13,5,11,10,12,14,9,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step134888 : Forces 14 118 14 [1,3,0,7,13,5,11,10,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step161751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134889 : Forces 14 118 14 [1,3,0,7,0,5,11,10,12,13,9,6,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step90887 : Forces 14 118 13 [1,3,0,7,0,5,11,10,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step134886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134887⟩, True.intro⟩, step134888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90888 : Forces 14 118 13 [1,3,0,7,0,5,11,10,0,12,9,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step51834 : Forces 14 118 12 [1,3,0,7,0,5,11,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step90884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90885⟩, True.intro⟩, step90886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90887⟩, step90888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90889 : Forces 14 118 13 [1,3,0,7,0,5,0,10,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90890 : Forces 14 118 13 [1,3,12,7,0,5,0,10,11,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90891 : Forces 14 118 13 [1,3,0,7,12,5,0,10,11,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step90892 : Forces 14 118 13 [1,3,0,7,0,5,12,10,11,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90893 : Forces 14 118 13 [1,3,0,7,0,5,0,10,11,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step51835 : Forces 14 118 12 [1,3,0,7,0,5,0,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step90889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90890⟩, True.intro⟩, step90891⟩, True.intro⟩, step90892⟩, True.intro⟩, True.intro⟩, step90893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90894 : Forces 14 118 13 [1,3,0,7,0,5,0,10,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step90895 : Forces 14 118 13 [1,3,12,7,0,5,0,10,0,11,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90896 : Forces 14 118 13 [1,3,0,7,12,5,0,10,0,11,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step90897 : Forces 14 118 13 [1,3,0,7,0,5,12,10,0,11,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90898 : Forces 14 118 13 [1,3,0,7,0,5,0,10,12,11,9,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51836 : Forces 14 118 12 [1,3,0,7,0,5,0,10,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step90894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90895⟩, True.intro⟩, step90896⟩, True.intro⟩, step90897⟩, True.intro⟩, step90898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28142 : Forces 14 118 11 [1,3,0,7,0,5,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step51831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51832⟩, True.intro⟩, step51833⟩, True.intro⟩, step51834⟩, True.intro⟩, step51835⟩, step51836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51837 : Forces 14 118 12 [1,3,0,7,0,5,0,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step51838 : Forces 14 118 12 [1,3,11,7,0,5,0,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step90899 : Forces 14 118 13 [1,3,0,7,11,5,0,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step90900 : Forces 14 118 13 [1,3,12,7,11,5,0,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90901 : Forces 14 118 13 [1,3,0,7,11,5,12,0,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90902 : Forces 14 118 13 [1,3,0,7,11,5,0,12,10,0,9,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step90903 : Forces 14 118 13 [1,3,0,7,11,5,0,0,10,12,9,6,2] [] Required := by
  refine priced 10000 [(185,p 0x36a94730939441c834618830c2),(556,p 0x2e992730839439c834518828c2),(370,p 0x2a990730739439c824418820c2)] ?_
  decide +kernel

theorem step51839 : Forces 14 118 12 [1,3,0,7,11,5,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step90899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90901⟩, step90902⟩, True.intro⟩, step90903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90904 : Forces 14 118 13 [1,3,0,7,0,5,11,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90905 : Forces 14 118 13 [1,3,12,7,0,5,11,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90906 : Forces 14 118 13 [1,3,0,7,12,5,11,0,10,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step134890 : Forces 14 118 14 [1,3,0,7,0,5,11,12,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134891 : Forces 14 118 14 [1,3,13,7,0,5,11,12,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step161754 : Forces 14 118 15 [1,3,0,7,13,5,11,12,10,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step161755 : Forces 14 118 15 [1,3,14,7,13,5,11,12,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161756 : Forces 14 118 15 [1,3,0,7,13,5,11,12,10,14,9,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step134892 : Forces 14 118 14 [1,3,0,7,13,5,11,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step161754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134893 : Forces 14 118 14 [1,3,0,7,0,5,11,12,10,13,9,6,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step90907 : Forces 14 118 13 [1,3,0,7,0,5,11,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step134890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134891⟩, True.intro⟩, step134892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90908 : Forces 14 118 13 [1,3,0,7,0,5,11,0,10,12,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51840 : Forces 14 118 12 [1,3,0,7,0,5,11,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step90904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90905⟩, True.intro⟩, step90906⟩, True.intro⟩, True.intro⟩, step90907⟩, True.intro⟩, step90908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90909 : Forces 14 118 13 [1,3,0,7,0,5,0,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90910 : Forces 14 118 13 [1,3,12,7,0,5,0,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90911 : Forces 14 118 13 [1,3,0,7,12,5,0,11,10,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step90912 : Forces 14 118 13 [1,3,0,7,0,5,12,11,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90913 : Forces 14 118 13 [1,3,0,7,0,5,0,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step51841 : Forces 14 118 12 [1,3,0,7,0,5,0,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step90909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90910⟩, True.intro⟩, step90911⟩, True.intro⟩, step90912⟩, True.intro⟩, True.intro⟩, step90913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51842 : Forces 14 118 12 [1,3,0,7,0,5,0,0,10,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step28143 : Forces 14 118 11 [1,3,0,7,0,5,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step51837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51838⟩, True.intro⟩, step51839⟩, True.intro⟩, step51840⟩, step51841⟩, True.intro⟩, step51842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28144 : Forces 14 118 11 [1,3,0,7,0,5,0,0,0,10,9,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1755120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step14919 : Forces 14 118 10 [1,3,0,7,0,5,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step28138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28139⟩, True.intro⟩, step28140⟩, True.intro⟩, step28141⟩, step28142⟩, step28143⟩, step28144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14920 : Forces 14 118 10 [1,3,0,0,7,5,0,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step14921 : Forces 14 118 10 [1,3,9,0,7,5,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step14922 : Forces 14 118 10 [1,3,0,9,7,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 9997 [(139,p 0xdb6db6a94730939441c834618830c2),(694,p 0xdb6daea92730839441c834618830c2),(278,p 0x36aa689e39cc)] ?_
  decide +kernel

end Pure14L118
