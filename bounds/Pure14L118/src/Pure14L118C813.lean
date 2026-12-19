import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38436 : Forces 14 118 11 [1,6,0,8,0,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step72855 : Forces 14 118 12 [1,6,10,8,0,4,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step72856 : Forces 14 118 12 [1,6,10,8,11,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step119979 : Forces 14 118 13 [1,6,10,8,0,4,11,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step119980 : Forces 14 118 13 [1,6,10,8,12,4,11,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step119981 : Forces 14 118 13 [1,6,10,8,0,4,11,12,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6d529491a2948)] ?_
  decide +kernel

theorem step153868 : Forces 14 118 14 [1,6,10,8,0,4,11,0,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step153869 : Forces 14 118 14 [1,6,10,8,13,4,11,0,9,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step153870 : Forces 14 118 14 [1,6,10,8,0,4,11,13,9,12,0,3,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step153871 : Forces 14 118 14 [1,6,10,8,0,4,11,0,9,12,13,3,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step119982 : Forces 14 118 13 [1,6,10,8,0,4,11,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step153868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153869⟩, True.intro⟩, True.intro⟩, step153870⟩, True.intro⟩, True.intro⟩, step153871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119983 : Forces 14 118 13 [1,6,10,8,0,4,11,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72857 : Forces 14 118 12 [1,6,10,8,0,4,11,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step119979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119980⟩, True.intro⟩, True.intro⟩, step119981⟩, True.intro⟩, step119982⟩, step119983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119984 : Forces 14 118 13 [1,6,10,8,0,4,0,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step119985 : Forces 14 118 13 [1,6,10,8,12,4,0,11,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step119986 : Forces 14 118 13 [1,6,10,8,0,4,12,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step153872 : Forces 14 118 14 [1,6,10,8,0,4,0,11,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153873 : Forces 14 118 14 [1,6,10,8,13,4,0,11,9,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step153874 : Forces 14 118 14 [1,6,10,8,0,4,13,11,9,12,0,3,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step153875 : Forces 14 118 14 [1,6,10,8,0,4,0,11,9,12,13,3,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step119987 : Forces 14 118 13 [1,6,10,8,0,4,0,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step153872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153873⟩, True.intro⟩, step153874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119988 : Forces 14 118 13 [1,6,10,8,0,4,0,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72858 : Forces 14 118 12 [1,6,10,8,0,4,0,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step119984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119985⟩, True.intro⟩, step119986⟩, True.intro⟩, True.intro⟩, step119987⟩, step119988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119989 : Forces 14 118 13 [1,6,10,8,0,4,0,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step119990 : Forces 14 118 13 [1,6,10,8,12,4,0,0,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step119991 : Forces 14 118 13 [1,6,10,8,0,4,12,0,9,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step153876 : Forces 14 118 14 [1,6,10,8,0,4,0,12,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153877 : Forces 14 118 14 [1,6,10,8,13,4,0,12,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step153878 : Forces 14 118 14 [1,6,10,8,0,4,13,12,9,11,0,3,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step153879 : Forces 14 118 14 [1,6,10,8,0,4,0,12,9,11,13,3,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step119992 : Forces 14 118 13 [1,6,10,8,0,4,0,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step153876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153877⟩, True.intro⟩, step153878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119993 : Forces 14 118 13 [1,6,10,8,0,4,0,0,9,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72859 : Forces 14 118 12 [1,6,10,8,0,4,0,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step119989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119990⟩, True.intro⟩, step119991⟩, step119992⟩, True.intro⟩, True.intro⟩, step119993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72860 : Forces 14 118 12 [1,6,10,8,0,4,0,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38437 : Forces 14 118 11 [1,6,10,8,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72856⟩, True.intro⟩, step72857⟩, step72858⟩, True.intro⟩, step72859⟩, step72860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38438 : Forces 14 118 11 [1,6,0,8,10,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step72861 : Forces 14 118 12 [1,6,0,8,0,4,10,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step119994 : Forces 14 118 13 [1,6,11,8,0,4,10,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step119995 : Forces 14 118 13 [1,6,11,8,12,4,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step119996 : Forces 14 118 13 [1,6,11,8,0,4,10,12,9,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step153880 : Forces 14 118 14 [1,6,11,8,0,4,10,0,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step153881 : Forces 14 118 14 [1,6,11,8,13,4,10,0,9,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step178953 : Forces 14 118 16 [1,6,11,8,0,4,10,13,9,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step178954 : Forces 14 118 16 [1,6,11,8,15,4,10,13,9,12,0,3,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step178955 : Forces 14 118 16 [1,6,11,8,0,4,10,13,9,12,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step170211 : Forces 14 118 15 [1,6,11,8,0,4,10,13,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step178953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153882 : Forces 14 118 14 [1,6,11,8,0,4,10,13,9,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step170211
  decide +kernel

theorem step153883 : Forces 14 118 14 [1,6,11,8,0,4,10,0,9,12,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step119997 : Forces 14 118 13 [1,6,11,8,0,4,10,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step153880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153881⟩, True.intro⟩, True.intro⟩, step153882⟩, True.intro⟩, True.intro⟩, step153883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119998 : Forces 14 118 13 [1,6,11,8,0,4,10,0,9,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72862 : Forces 14 118 12 [1,6,11,8,0,4,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step119994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119995⟩, True.intro⟩, True.intro⟩, step119996⟩, True.intro⟩, step119997⟩, step119998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72863 : Forces 14 118 12 [1,6,0,8,11,4,10,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(342,p 0x36d9aa49b29071483094144a083c618830c2),(513,p 0x1b6cd524a928389418420a34518828c2),(427,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step119999 : Forces 14 118 13 [1,6,0,8,0,4,10,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step120000 : Forces 14 118 13 [1,6,12,8,0,4,10,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step120001 : Forces 14 118 13 [1,6,0,8,12,4,10,11,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step120002 : Forces 14 118 13 [1,6,0,8,0,4,10,11,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step153884 : Forces 14 118 14 [1,6,0,8,0,4,10,11,9,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step153885 : Forces 14 118 14 [1,6,13,8,0,4,10,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step153886 : Forces 14 118 14 [1,6,0,8,13,4,10,11,9,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step153887 : Forces 14 118 14 [1,6,0,8,0,4,10,11,9,13,12,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step120003 : Forces 14 118 13 [1,6,0,8,0,4,10,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step153884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153885⟩, True.intro⟩, step153886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72864 : Forces 14 118 12 [1,6,0,8,0,4,10,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step119999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120000⟩, True.intro⟩, step120001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120002⟩, step120003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120004 : Forces 14 118 13 [1,6,0,8,0,4,10,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120005 : Forces 14 118 13 [1,6,12,8,0,4,10,0,9,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120006 : Forces 14 118 13 [1,6,0,8,12,4,10,0,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step153888 : Forces 14 118 14 [1,6,0,8,0,4,10,12,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step153889 : Forces 14 118 14 [1,6,13,8,0,4,10,12,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step153890 : Forces 14 118 14 [1,6,0,8,13,4,10,12,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step153891 : Forces 14 118 14 [1,6,0,8,0,4,10,12,9,11,13,3,2] [] Required := by
  refine priced 10005 [(455,p 0x22414834518828c2),(909,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step120007 : Forces 14 118 13 [1,6,0,8,0,4,10,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step153888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153889⟩, True.intro⟩, step153890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120008 : Forces 14 118 13 [1,6,0,8,0,4,10,0,9,11,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step72865 : Forces 14 118 12 [1,6,0,8,0,4,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step120004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120005⟩, True.intro⟩, step120006⟩, True.intro⟩, True.intro⟩, step120007⟩, True.intro⟩, True.intro⟩, step120008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72866 : Forces 14 118 12 [1,6,0,8,0,4,10,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38439 : Forces 14 118 11 [1,6,0,8,0,4,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72862⟩, True.intro⟩, step72863⟩, True.intro⟩, True.intro⟩, step72864⟩, True.intro⟩, step72865⟩, step72866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72867 : Forces 14 118 12 [1,6,0,8,0,4,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step72868 : Forces 14 118 12 [1,6,11,8,0,4,0,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step72869 : Forces 14 118 12 [1,6,0,8,11,4,0,10,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step120009 : Forces 14 118 13 [1,6,0,8,0,4,11,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step120010 : Forces 14 118 13 [1,6,12,8,0,4,11,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step120011 : Forces 14 118 13 [1,6,0,8,12,4,11,10,9,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step120012 : Forces 14 118 13 [1,6,0,8,0,4,11,10,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step120013 : Forces 14 118 13 [1,6,0,8,0,4,11,10,9,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step72870 : Forces 14 118 12 [1,6,0,8,0,4,11,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step120009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120010⟩, True.intro⟩, step120011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120012⟩, step120013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120014 : Forces 14 118 13 [1,6,0,8,0,4,0,10,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120015 : Forces 14 118 13 [1,6,12,8,0,4,0,10,9,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120016 : Forces 14 118 13 [1,6,0,8,12,4,0,10,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step153892 : Forces 14 118 14 [1,6,0,8,0,4,12,10,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step153893 : Forces 14 118 14 [1,6,13,8,0,4,12,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step153894 : Forces 14 118 14 [1,6,0,8,13,4,12,10,9,11,0,3,2] [] Required := by
  refine priced 5001 [(345,p 0xd9ab50d5a46ad03c618830c2),(86,p 0x6ad624418820c2)] ?_
  decide +kernel

theorem step153895 : Forces 14 118 14 [1,6,0,8,0,4,12,10,9,11,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step120017 : Forces 14 118 13 [1,6,0,8,0,4,12,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step153892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153893⟩, True.intro⟩, step153894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120018 : Forces 14 118 13 [1,6,0,8,0,4,0,10,9,11,12,3,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step72871 : Forces 14 118 12 [1,6,0,8,0,4,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step120014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120015⟩, True.intro⟩, step120016⟩, True.intro⟩, step120017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120019 : Forces 14 118 13 [1,6,0,8,0,4,0,10,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step120020 : Forces 14 118 13 [1,6,12,8,0,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step120021 : Forces 14 118 13 [1,6,0,8,12,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step120022 : Forces 14 118 13 [1,6,0,8,0,4,12,10,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step120023 : Forces 14 118 13 [1,6,0,8,0,4,0,10,9,12,11,3,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step72872 : Forces 14 118 12 [1,6,0,8,0,4,0,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step120019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120020⟩, True.intro⟩, step120021⟩, True.intro⟩, step120022⟩, True.intro⟩, True.intro⟩, step120023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38440 : Forces 14 118 11 [1,6,0,8,0,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72868⟩, True.intro⟩, step72869⟩, True.intro⟩, step72870⟩, True.intro⟩, True.intro⟩, step72871⟩, step72872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72873 : Forces 14 118 12 [1,6,0,8,0,4,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step72874 : Forces 14 118 12 [1,6,11,8,0,4,0,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step72875 : Forces 14 118 12 [1,6,0,8,11,4,0,0,9,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step120024 : Forces 14 118 13 [1,6,0,8,0,4,11,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120025 : Forces 14 118 13 [1,6,12,8,0,4,11,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120026 : Forces 14 118 13 [1,6,0,8,12,4,11,0,9,10,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step153896 : Forces 14 118 14 [1,6,0,8,0,4,11,12,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step153897 : Forces 14 118 14 [1,6,13,8,0,4,11,12,9,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step153898 : Forces 14 118 14 [1,6,0,8,13,4,11,12,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step153899 : Forces 14 118 14 [1,6,0,8,0,4,11,12,9,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step120027 : Forces 14 118 13 [1,6,0,8,0,4,11,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step153896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153897⟩, True.intro⟩, step153898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120028 : Forces 14 118 13 [1,6,0,8,0,4,11,0,9,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step72876 : Forces 14 118 12 [1,6,0,8,0,4,11,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step120024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120025⟩, True.intro⟩, step120026⟩, True.intro⟩, True.intro⟩, step120027⟩, True.intro⟩, True.intro⟩, step120028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120029 : Forces 14 118 13 [1,6,0,8,0,4,0,11,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120030 : Forces 14 118 13 [1,6,12,8,0,4,0,11,9,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120031 : Forces 14 118 13 [1,6,0,8,12,4,0,11,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step153900 : Forces 14 118 14 [1,6,0,8,0,4,12,11,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step153901 : Forces 14 118 14 [1,6,13,8,0,4,12,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step153902 : Forces 14 118 14 [1,6,0,8,13,4,12,11,9,10,0,3,2] [] Required := by
  refine priced 125 [(10,p 0xd9ab50d5a45ad034518828c2),(1,p 0xd9ab50d5a45ad02c418820c2),(3,p 0x6cb5a85ad224418820c2)] ?_
  decide +kernel

theorem step153903 : Forces 14 118 14 [1,6,0,8,0,4,12,11,9,10,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step120032 : Forces 14 118 13 [1,6,0,8,0,4,12,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step153900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153901⟩, True.intro⟩, step153902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120033 : Forces 14 118 13 [1,6,0,8,0,4,0,11,9,10,12,3,2] [] Required := by
  refine priced 10003 [(227,p 0x1528e626394834618830c2),(228,p 0x1524e622394834618830c2),(454,p 0x1324e61e314824418820c2),(227,p 0x1120e61e314824418818c2),(228,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step72877 : Forces 14 118 12 [1,6,0,8,0,4,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step120029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120030⟩, True.intro⟩, step120031⟩, True.intro⟩, step120032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72878 : Forces 14 118 12 [1,6,0,8,0,4,0,0,9,10,11,3,2] [] Required := by
  refine priced 10001 [(19,p 0x6d524e62649483c618830c2),(651,p 0x5d524e622394834518828c2),(10,p 0x55324e61e39482c418820c2),(19,p 0x55324e61e314824418820c2),(340,p 0x55320e61e314824418820c2),(9,p 0x4d320e61e314824418820c2),(142,p 0x4d320e61a314824418820c2),(19,p 0x4d320e616294824418820c2),(113,p 0x2239ce)] ?_
  decide +kernel

theorem step38441 : Forces 14 118 11 [1,6,0,8,0,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step72873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72874⟩, True.intro⟩, step72875⟩, True.intro⟩, step72876⟩, step72877⟩, True.intro⟩, True.intro⟩, step72878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72879 : Forces 14 118 12 [1,6,0,8,0,4,0,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step72880 : Forces 14 118 12 [1,6,11,8,0,4,0,0,9,0,10,3,2] [] Required := by
  refine priced 5 [(1,p 0x3252924d11ce61a2948),(1,p 0x52944cf1ce6162948)] ?_
  decide +kernel

theorem step72881 : Forces 14 118 12 [1,6,0,8,11,4,0,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step72882 : Forces 14 118 12 [1,6,0,8,0,4,11,0,9,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step120034 : Forces 14 118 13 [1,6,0,8,0,4,0,11,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step120035 : Forces 14 118 13 [1,6,12,8,0,4,0,11,9,0,10,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step120036 : Forces 14 118 13 [1,6,0,8,12,4,0,11,9,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step170212 : Forces 14 118 15 [1,6,0,8,0,4,12,11,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170213 : Forces 14 118 15 [1,6,14,8,0,4,12,11,9,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step186014 : Forces 14 118 18 [1,6,0,8,14,4,12,11,9,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186015 : Forces 14 118 18 [1,6,17,8,14,4,12,11,9,0,10,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step186016 : Forces 14 118 18 [1,6,0,8,14,4,12,11,9,17,10,3,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step184013 : Forces 14 118 17 [1,6,0,8,14,4,12,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step186014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178956 : Forces 14 118 16 [1,6,0,8,14,4,12,11,9,0,10,3,2] [] Required := by
  refine advance 5 7 ?_ step184013
  decide +kernel

theorem step170214 : Forces 14 118 15 [1,6,0,8,14,4,12,11,9,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178956
  decide +kernel

theorem step170215 : Forces 14 118 15 [1,6,0,8,0,4,12,11,9,14,10,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step153904 : Forces 14 118 14 [1,6,0,8,0,4,12,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step170212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170213⟩, True.intro⟩, step170214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120037 : Forces 14 118 13 [1,6,0,8,0,4,12,11,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153904
  decide +kernel

theorem step120038 : Forces 14 118 13 [1,6,0,8,0,4,0,11,9,12,10,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step72883 : Forces 14 118 12 [1,6,0,8,0,4,0,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step120034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120035⟩, True.intro⟩, step120036⟩, True.intro⟩, step120037⟩, True.intro⟩, True.intro⟩, step120038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72884 : Forces 14 118 12 [1,6,0,8,0,4,0,0,9,11,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step38442 : Forces 14 118 11 [1,6,0,8,0,4,0,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step72879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72880⟩, True.intro⟩, step72881⟩, True.intro⟩, step72882⟩, step72883⟩, True.intro⟩, step72884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20710 : Forces 14 118 10 [1,6,0,8,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38437⟩, True.intro⟩, step38438⟩, True.intro⟩, step38439⟩, step38440⟩, True.intro⟩, step38441⟩, step38442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38443 : Forces 14 118 11 [1,6,0,8,0,4,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step72885 : Forces 14 118 12 [1,6,10,8,0,4,0,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea9273111ca40c51852882942),(2,p 0xd9ab51555320e61e3148),(2,p 0x6ad64d3447398314a)] ?_
  decide +kernel

theorem step72886 : Forces 14 118 12 [1,6,10,8,11,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step72887 : Forces 14 118 12 [1,6,10,8,0,4,11,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(227,p 0x366ad46d529071483111ca40e51862883142),(1137,p 0x6cd5a8aaa4a0e21061e3148),(227,p 0x6cc5a8aa6420e21061e3148)] ?_
  decide +kernel

theorem step72888 : Forces 14 118 12 [1,6,10,8,0,4,0,11,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step120039 : Forces 14 118 13 [1,6,10,8,0,4,0,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step120040 : Forces 14 118 13 [1,6,10,8,12,4,0,0,11,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step120041 : Forces 14 118 13 [1,6,10,8,0,4,12,0,11,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step153905 : Forces 14 118 14 [1,6,10,8,0,4,0,12,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153906 : Forces 14 118 14 [1,6,10,8,13,4,0,12,11,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step153907 : Forces 14 118 14 [1,6,10,8,0,4,13,12,11,9,0,3,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step153908 : Forces 14 118 14 [1,6,10,8,0,4,0,12,11,9,13,3,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step120042 : Forces 14 118 13 [1,6,10,8,0,4,0,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step153905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153906⟩, True.intro⟩, step153907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120043 : Forces 14 118 13 [1,6,10,8,0,4,0,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72889 : Forces 14 118 12 [1,6,10,8,0,4,0,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step120039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120040⟩, True.intro⟩, step120041⟩, step120042⟩, True.intro⟩, True.intro⟩, step120043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72890 : Forces 14 118 12 [1,6,10,8,0,4,0,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38444 : Forces 14 118 11 [1,6,10,8,0,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72886⟩, True.intro⟩, step72887⟩, step72888⟩, step72889⟩, True.intro⟩, step72890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38445 : Forces 14 118 11 [1,6,0,8,10,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x6cd5a8db6a94730939441c834618830c2),(278,p 0x6cd5a8daea92730839441c834618830c2),(185,p 0x6cd5a8daa992730839439c834518828c2),(185,p 0x366ad455344839839ca24318818c2),(185,p 0x366ad455344739839ca24318818c2)] ?_
  decide +kernel

theorem step72891 : Forces 14 118 12 [1,6,0,8,0,4,10,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step72892 : Forces 14 118 12 [1,6,11,8,0,4,10,0,0,9,0,3,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071483111ca40e51862883142),(577,p 0x6cd5a8aaa4a0e21061e3148),(64,p 0x6cd5a8aa6420e21061e3148)] ?_
  decide +kernel

theorem step72893 : Forces 14 118 12 [1,6,0,8,11,4,10,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step120044 : Forces 14 118 13 [1,6,0,8,0,4,10,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step120045 : Forces 14 118 13 [1,6,12,8,0,4,10,11,0,9,0,3,2] [] Required := by
  refine priced 5001 [(111,p 0x1b356a365250292714931120a40e51862883142),(667,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step120046 : Forces 14 118 13 [1,6,0,8,12,4,10,11,0,9,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0xd9ab51b352814938a4984a4a3c618830c2),(271,p 0x6cd5a8b94940949c4a4c24418820c2),(810,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step120047 : Forces 14 118 13 [1,6,0,8,0,4,10,11,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step120048 : Forces 14 118 13 [1,6,0,8,0,4,10,11,0,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step72894 : Forces 14 118 12 [1,6,0,8,0,4,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120045⟩, True.intro⟩, step120046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120047⟩, True.intro⟩, step120048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120049 : Forces 14 118 13 [1,6,0,8,0,4,10,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120050 : Forces 14 118 13 [1,6,12,8,0,4,10,0,11,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120051 : Forces 14 118 13 [1,6,0,8,12,4,10,0,11,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step153909 : Forces 14 118 14 [1,6,0,8,0,4,10,12,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step153910 : Forces 14 118 14 [1,6,13,8,0,4,10,12,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step153911 : Forces 14 118 14 [1,6,0,8,13,4,10,12,11,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad234518828c2),(278,p 0x6cd5a86ad224418820c2)] ?_
  decide +kernel

theorem step153912 : Forces 14 118 14 [1,6,0,8,0,4,10,12,11,9,13,3,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step120052 : Forces 14 118 13 [1,6,0,8,0,4,10,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step153909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153910⟩, True.intro⟩, step153911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120053 : Forces 14 118 13 [1,6,0,8,0,4,10,0,11,9,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step72895 : Forces 14 118 12 [1,6,0,8,0,4,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step120049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120050⟩, True.intro⟩, step120051⟩, True.intro⟩, True.intro⟩, step120052⟩, True.intro⟩, True.intro⟩, step120053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72896 : Forces 14 118 12 [1,6,0,8,0,4,10,0,0,9,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38446 : Forces 14 118 11 [1,6,0,8,0,4,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72892⟩, True.intro⟩, step72893⟩, True.intro⟩, True.intro⟩, step72894⟩, step72895⟩, True.intro⟩, step72896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72897 : Forces 14 118 12 [1,6,0,8,0,4,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step120054 : Forces 14 118 13 [1,6,11,8,0,4,0,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120055 : Forces 14 118 13 [1,6,11,8,12,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step120056 : Forces 14 118 13 [1,6,11,8,0,4,12,10,0,9,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step153913 : Forces 14 118 14 [1,6,11,8,0,4,0,10,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step153914 : Forces 14 118 14 [1,6,11,8,13,4,0,10,12,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step153915 : Forces 14 118 14 [1,6,11,8,0,4,13,10,12,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step153916 : Forces 14 118 14 [1,6,11,8,0,4,0,10,12,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120057 : Forces 14 118 13 [1,6,11,8,0,4,0,10,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step153913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153914⟩, True.intro⟩, step153915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120058 : Forces 14 118 13 [1,6,11,8,0,4,0,10,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72898 : Forces 14 118 12 [1,6,11,8,0,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120055⟩, True.intro⟩, step120056⟩, True.intro⟩, step120057⟩, True.intro⟩, step120058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72899 : Forces 14 118 12 [1,6,0,8,11,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad46cd4a0a94730939441c834618830c2),(555,p 0x1b356a2a4a5044839839ca24418820c2)] ?_
  decide +kernel

theorem step120059 : Forces 14 118 13 [1,6,0,8,0,4,11,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step120060 : Forces 14 118 13 [1,6,12,8,0,4,11,10,0,9,0,3,2] [] Required := by
  refine priced 5001 [(111,p 0x1b356a365250292714931120a40e51862883142),(667,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step120061 : Forces 14 118 13 [1,6,0,8,12,4,11,10,0,9,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0xd9ab51b352814938a4984a4a3c618830c2),(271,p 0x6cd5a8b94940949c4a4c24418820c2),(810,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step120062 : Forces 14 118 13 [1,6,0,8,0,4,11,10,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step120063 : Forces 14 118 13 [1,6,0,8,0,4,11,10,0,9,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step72900 : Forces 14 118 12 [1,6,0,8,0,4,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120060⟩, True.intro⟩, step120061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120062⟩, True.intro⟩, step120063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120064 : Forces 14 118 13 [1,6,0,8,0,4,0,10,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120065 : Forces 14 118 13 [1,6,12,8,0,4,0,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step120066 : Forces 14 118 13 [1,6,0,8,12,4,0,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step153917 : Forces 14 118 14 [1,6,0,8,0,4,12,10,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step153918 : Forces 14 118 14 [1,6,13,8,0,4,12,10,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step153919 : Forces 14 118 14 [1,6,0,8,13,4,12,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step153920 : Forces 14 118 14 [1,6,0,8,0,4,12,10,11,9,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step120067 : Forces 14 118 13 [1,6,0,8,0,4,12,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step153917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153918⟩, True.intro⟩, step153919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120068 : Forces 14 118 13 [1,6,0,8,0,4,0,10,11,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step72901 : Forces 14 118 12 [1,6,0,8,0,4,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step120064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120065⟩, True.intro⟩, step120066⟩, True.intro⟩, step120067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72902 : Forces 14 118 12 [1,6,0,8,0,4,0,10,0,9,11,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38447 : Forces 14 118 11 [1,6,0,8,0,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72898⟩, True.intro⟩, step72899⟩, True.intro⟩, step72900⟩, True.intro⟩, step72901⟩, True.intro⟩, step72902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72903 : Forces 14 118 12 [1,6,0,8,0,4,0,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step72904 : Forces 14 118 12 [1,6,11,8,0,4,0,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step72905 : Forces 14 118 12 [1,6,0,8,11,4,0,0,10,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step120069 : Forces 14 118 13 [1,6,0,8,0,4,11,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step120070 : Forces 14 118 13 [1,6,12,8,0,4,11,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120071 : Forces 14 118 13 [1,6,0,8,12,4,11,0,10,9,0,3,2] [] Required := by
  refine priced 5001 [(95,p 0x1b356a1ab49b2907148309414420834618830c2),(143,p 0xd9ab50d5a4a948389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a34518828c2),(143,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step153921 : Forces 14 118 14 [1,6,0,8,0,4,11,12,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step153922 : Forces 14 118 14 [1,6,13,8,0,4,11,12,10,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step153923 : Forces 14 118 14 [1,6,0,8,13,4,11,12,10,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad234518828c2),(278,p 0x6cd5a86ad224418820c2)] ?_
  decide +kernel

theorem step153924 : Forces 14 118 14 [1,6,0,8,0,4,11,12,10,9,13,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step120072 : Forces 14 118 13 [1,6,0,8,0,4,11,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step153921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153922⟩, True.intro⟩, step153923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120073 : Forces 14 118 13 [1,6,0,8,0,4,11,0,10,9,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step72906 : Forces 14 118 12 [1,6,0,8,0,4,11,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step120069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120070⟩, True.intro⟩, step120071⟩, True.intro⟩, True.intro⟩, step120072⟩, True.intro⟩, True.intro⟩, step120073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120074 : Forces 14 118 13 [1,6,0,8,0,4,0,11,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120075 : Forces 14 118 13 [1,6,12,8,0,4,0,11,10,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120076 : Forces 14 118 13 [1,6,0,8,12,4,0,11,10,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step153925 : Forces 14 118 14 [1,6,0,8,0,4,12,11,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step153926 : Forces 14 118 14 [1,6,13,8,0,4,12,11,10,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step153927 : Forces 14 118 14 [1,6,0,8,13,4,12,11,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step153928 : Forces 14 118 14 [1,6,0,8,0,4,12,11,10,9,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step120077 : Forces 14 118 13 [1,6,0,8,0,4,12,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step153925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153926⟩, True.intro⟩, step153927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120078 : Forces 14 118 13 [1,6,0,8,0,4,0,11,10,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step72907 : Forces 14 118 12 [1,6,0,8,0,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step120074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120075⟩, True.intro⟩, step120076⟩, True.intro⟩, step120077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72908 : Forces 14 118 12 [1,6,0,8,0,4,0,0,10,9,11,3,2] [] Required := by
  refine priced 10001 [(113,p 0x6d528e62a394834618830c2),(440,p 0x5d524e622394834518828c2),(11,p 0x55320e622314824418820c2),(599,p 0x55320e61e314824418820c2),(11,p 0x55120e61e294824318818c2),(130,p 0x113c7398314a1c318818c2),(50,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step38448 : Forces 14 118 11 [1,6,0,8,0,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step72903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72904⟩, True.intro⟩, step72905⟩, True.intro⟩, step72906⟩, step72907⟩, True.intro⟩, True.intro⟩, step72908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38449 : Forces 14 118 11 [1,6,0,8,0,4,0,0,0,9,10,3,2] [] Required := by
  refine priced 10000 [(385,p 0x1b55120e61e394824418820c2),(384,p 0x1b55120e61e314824418820c2),(385,p 0x174d120e61e314824418820c2),(769,p 0x154d11ce61a314824318818c2),(769,p 0x4d13c7398294a)] ?_
  decide +kernel

theorem step20711 : Forces 14 118 10 [1,6,0,8,0,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38444⟩, True.intro⟩, step38445⟩, True.intro⟩, step38446⟩, step38447⟩, step38448⟩, True.intro⟩, step38449⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
