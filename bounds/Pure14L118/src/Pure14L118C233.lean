import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28194 : Forces 14 118 11 [1,3,0,0,0,5,7,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step28195 : Forces 14 118 11 [1,3,10,0,0,5,7,0,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step51951 : Forces 14 118 12 [1,3,0,10,0,5,7,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51952 : Forces 14 118 12 [1,3,11,10,0,5,7,0,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a508420294a)] ?_
  decide +kernel

theorem step51953 : Forces 14 118 12 [1,3,0,10,11,5,7,0,9,0,0,6,2] [] Required := by
  refine priced 10003 [(270,p 0x36d9aa497290714830941442083c618830c2),(271,p 0x36d9aa4972907148309414420834618830c2),(270,p 0x36d9aa4952907128309414420834618830c2),(811,p 0x2e5294)] ?_
  decide +kernel

theorem step51954 : Forces 14 118 12 [1,3,0,10,0,5,7,11,9,0,0,6,2] [] Required := by
  refine priced 10000 [(87,p 0x36d9aa48b520528e29462641483c618830c2),(609,p 0xdb65a92294822394824418820c2),(695,p 0xdb6529229481e314824418820c2),(174,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step134984 : Forces 14 118 14 [1,3,0,10,0,5,7,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step161830 : Forces 14 118 15 [1,3,13,10,0,5,7,0,9,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step161831 : Forces 14 118 15 [1,3,13,10,14,5,7,0,9,11,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step161832 : Forces 14 118 15 [1,3,13,10,0,5,7,14,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step161833 : Forces 14 118 15 [1,3,13,10,0,5,7,0,9,11,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step134985 : Forces 14 118 14 [1,3,13,10,0,5,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step161830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161831⟩, True.intro⟩, True.intro⟩, step161832⟩, True.intro⟩, True.intro⟩, step161833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161834 : Forces 14 118 15 [1,3,0,10,13,5,7,0,9,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step161835 : Forces 14 118 15 [1,3,14,10,13,5,7,0,9,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step161836 : Forces 14 118 15 [1,3,0,10,13,5,7,14,9,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step161837 : Forces 14 118 15 [1,3,0,10,13,5,7,0,9,11,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step134986 : Forces 14 118 14 [1,3,0,10,13,5,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step161834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161836⟩, True.intro⟩, True.intro⟩, step161837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134987 : Forces 14 118 14 [1,3,0,10,0,5,7,13,9,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step161838 : Forces 14 118 15 [1,3,0,10,0,5,7,0,9,11,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step161839 : Forces 14 118 15 [1,3,14,10,0,5,7,0,9,11,13,6,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step161840 : Forces 14 118 15 [1,3,0,10,14,5,7,0,9,11,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step161841 : Forces 14 118 15 [1,3,0,10,0,5,7,14,9,11,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step134988 : Forces 14 118 14 [1,3,0,10,0,5,7,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step161838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161839⟩, True.intro⟩, step161840⟩, True.intro⟩, True.intro⟩, step161841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90932 : Forces 14 118 13 [1,3,0,10,0,5,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step134984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134985⟩, True.intro⟩, step134986⟩, True.intro⟩, True.intro⟩, step134987⟩, True.intro⟩, True.intro⟩, step134988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51955 : Forces 14 118 12 [1,3,0,10,0,5,7,0,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90932
  decide +kernel

theorem step134989 : Forces 14 118 14 [1,3,0,10,0,5,7,0,9,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step134990 : Forces 14 118 14 [1,3,13,10,0,5,7,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step161842 : Forces 14 118 15 [1,3,0,10,13,5,7,0,9,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step161843 : Forces 14 118 15 [1,3,14,10,13,5,7,0,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161844 : Forces 14 118 15 [1,3,0,10,13,5,7,14,9,0,11,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step161845 : Forces 14 118 15 [1,3,0,10,13,5,7,0,9,14,11,6,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step134991 : Forces 14 118 14 [1,3,0,10,13,5,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step161842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161844⟩, True.intro⟩, step161845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161846 : Forces 14 118 15 [1,3,0,10,0,5,7,13,9,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161847 : Forces 14 118 15 [1,3,14,10,0,5,7,13,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161848 : Forces 14 118 15 [1,3,0,10,14,5,7,13,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step161849 : Forces 14 118 15 [1,3,0,10,0,5,7,13,9,14,11,6,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step134992 : Forces 14 118 14 [1,3,0,10,0,5,7,13,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step161846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161847⟩, True.intro⟩, step161848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134993 : Forces 14 118 14 [1,3,0,10,0,5,7,0,9,13,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step90933 : Forces 14 118 13 [1,3,0,10,0,5,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step134989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134990⟩, True.intro⟩, step134991⟩, True.intro⟩, True.intro⟩, step134992⟩, True.intro⟩, step134993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51956 : Forces 14 118 12 [1,3,0,10,0,5,7,0,9,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step90933
  decide +kernel

theorem step28196 : Forces 14 118 11 [1,3,0,10,0,5,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step51951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51952⟩, True.intro⟩, step51953⟩, True.intro⟩, True.intro⟩, step51954⟩, True.intro⟩, step51955⟩, step51956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51957 : Forces 14 118 12 [1,3,0,0,10,5,7,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step51958 : Forces 14 118 12 [1,3,11,0,10,5,7,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51959 : Forces 14 118 12 [1,3,0,11,10,5,7,0,9,0,0,6,2] [] Required := by
  refine priced 10003 [(270,p 0x36d9aa497290714830941442083c618830c2),(271,p 0x36d9aa4972907148309414420834618830c2),(270,p 0x36d9aa4952907128309414420834618830c2),(811,p 0x2e5294)] ?_
  decide +kernel

theorem step51960 : Forces 14 118 12 [1,3,0,0,10,5,7,11,9,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step134994 : Forces 14 118 14 [1,3,0,0,10,5,7,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134995 : Forces 14 118 14 [1,3,13,0,10,5,7,0,9,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step134996 : Forces 14 118 14 [1,3,0,13,10,5,7,0,9,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step134997 : Forces 14 118 14 [1,3,0,0,10,5,7,13,9,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step161850 : Forces 14 118 15 [1,3,0,0,10,5,7,0,9,11,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step161851 : Forces 14 118 15 [1,3,14,0,10,5,7,0,9,11,13,6,2] [] Required := by
  refine priced 5 [(1,p 0x4c841c2908),(1,p 0x84202908),(1,p 0x84202108)] ?_
  decide +kernel

theorem step161852 : Forces 14 118 15 [1,3,0,14,10,5,7,0,9,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step161853 : Forces 14 118 15 [1,3,0,0,10,5,7,14,9,11,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step134998 : Forces 14 118 14 [1,3,0,0,10,5,7,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step161850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161851⟩, step161852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90934 : Forces 14 118 13 [1,3,0,0,10,5,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step134994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134995⟩, step134996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134997⟩, True.intro⟩, True.intro⟩, step134998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51961 : Forces 14 118 12 [1,3,0,0,10,5,7,0,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90934
  decide +kernel

theorem step134999 : Forces 14 118 14 [1,3,0,0,10,5,7,0,9,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step135000 : Forces 14 118 14 [1,3,13,0,10,5,7,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step161854 : Forces 14 118 15 [1,3,0,13,10,5,7,0,9,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step161855 : Forces 14 118 15 [1,3,14,13,10,5,7,0,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step161856 : Forces 14 118 15 [1,3,0,13,10,5,7,14,9,0,11,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step161857 : Forces 14 118 15 [1,3,0,13,10,5,7,0,9,14,11,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step135001 : Forces 14 118 14 [1,3,0,13,10,5,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step161854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161856⟩, True.intro⟩, step161857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135002 : Forces 14 118 14 [1,3,0,0,10,5,7,13,9,0,11,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step135003 : Forces 14 118 14 [1,3,0,0,10,5,7,0,9,13,11,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step90935 : Forces 14 118 13 [1,3,0,0,10,5,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step134999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135000⟩, step135001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135002⟩, True.intro⟩, step135003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51962 : Forces 14 118 12 [1,3,0,0,10,5,7,0,9,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step90935
  decide +kernel

theorem step28197 : Forces 14 118 11 [1,3,0,0,10,5,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step51957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51958⟩, step51959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51960⟩, True.intro⟩, step51961⟩, step51962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28198 : Forces 14 118 11 [1,3,0,0,0,5,7,10,9,0,0,6,2] [] Required := by
  refine priced 10002 [(238,p 0x36d96a48a520528e44f24418820c2),(238,p 0x1b6cb524529044f24418820c2),(238,p 0x1b6cb524529044d24418820c2),(357,p 0x1b6ca524529044d24418820c2),(119,p 0x1b6ca52452903cd24418820c2),(358,p 0x1b5ca52452903cd24418820c2),(238,p 0xdaa52923c91c318818c2)] ?_
  decide +kernel

theorem step51963 : Forces 14 118 12 [1,3,0,0,0,5,7,0,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step51964 : Forces 14 118 12 [1,3,11,0,0,5,7,0,9,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step135004 : Forces 14 118 14 [1,3,0,11,0,5,7,0,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step161858 : Forces 14 118 15 [1,3,13,11,0,5,7,0,9,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step161859 : Forces 14 118 15 [1,3,13,11,14,5,7,0,9,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step174153 : Forces 14 118 16 [1,3,13,11,0,5,7,14,9,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step174154 : Forces 14 118 16 [1,3,13,11,15,5,7,14,9,10,0,6,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step174155 : Forces 14 118 16 [1,3,13,11,0,5,7,14,9,10,15,6,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step161860 : Forces 14 118 15 [1,3,13,11,0,5,7,14,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step174153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161861 : Forces 14 118 15 [1,3,13,11,0,5,7,0,9,10,14,6,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step135005 : Forces 14 118 14 [1,3,13,11,0,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step161858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161859⟩, True.intro⟩, True.intro⟩, step161860⟩, True.intro⟩, True.intro⟩, step161861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161862 : Forces 14 118 15 [1,3,0,11,13,5,7,0,9,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step161863 : Forces 14 118 15 [1,3,14,11,13,5,7,0,9,10,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step161864 : Forces 14 118 15 [1,3,0,11,13,5,7,14,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step161865 : Forces 14 118 15 [1,3,0,11,13,5,7,0,9,10,14,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step135006 : Forces 14 118 14 [1,3,0,11,13,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step161862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161864⟩, True.intro⟩, True.intro⟩, step161865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161866 : Forces 14 118 15 [1,3,0,11,0,5,7,13,9,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step161867 : Forces 14 118 15 [1,3,14,11,0,5,7,13,9,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step161868 : Forces 14 118 15 [1,3,0,11,14,5,7,13,9,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step161869 : Forces 14 118 15 [1,3,0,11,0,5,7,13,9,10,14,6,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step135007 : Forces 14 118 14 [1,3,0,11,0,5,7,13,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step161866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161867⟩, True.intro⟩, step161868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135008 : Forces 14 118 14 [1,3,0,11,0,5,7,0,9,10,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step90936 : Forces 14 118 13 [1,3,0,11,0,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step135004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135005⟩, True.intro⟩, step135006⟩, True.intro⟩, True.intro⟩, step135007⟩, True.intro⟩, True.intro⟩, step135008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51965 : Forces 14 118 12 [1,3,0,11,0,5,7,0,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90936
  decide +kernel

theorem step135009 : Forces 14 118 14 [1,3,0,0,11,5,7,0,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step135010 : Forces 14 118 14 [1,3,13,0,11,5,7,0,9,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step161870 : Forces 14 118 15 [1,3,0,13,11,5,7,0,9,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step161871 : Forces 14 118 15 [1,3,14,13,11,5,7,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a)] ?_
  decide +kernel

theorem step161872 : Forces 14 118 15 [1,3,0,13,11,5,7,14,9,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step161873 : Forces 14 118 15 [1,3,0,13,11,5,7,0,9,10,14,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step135011 : Forces 14 118 14 [1,3,0,13,11,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step161870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161872⟩, True.intro⟩, True.intro⟩, step161873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135012 : Forces 14 118 14 [1,3,0,0,11,5,7,13,9,10,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0x366ad4356916b40f34518828c2),(217,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step135013 : Forces 14 118 14 [1,3,0,0,11,5,7,0,9,10,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step90937 : Forces 14 118 13 [1,3,0,0,11,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step135009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135010⟩, step135011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135012⟩, True.intro⟩, True.intro⟩, step135013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51966 : Forces 14 118 12 [1,3,0,0,11,5,7,0,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90937
  decide +kernel

theorem step51967 : Forces 14 118 12 [1,3,0,0,0,5,7,11,9,10,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a85ad244f2c418820c2),(740,p 0x6cd5a85ad244d24418820c2),(185,p 0x365ad43cb24418820c2),(186,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step51968 : Forces 14 118 12 [1,3,0,0,0,5,7,0,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28199 : Forces 14 118 11 [1,3,0,0,0,5,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step51963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51964⟩, step51965⟩, step51966⟩, True.intro⟩, True.intro⟩, step51967⟩, True.intro⟩, True.intro⟩, step51968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51969 : Forces 14 118 12 [1,3,0,0,0,5,7,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step51970 : Forces 14 118 12 [1,3,11,0,0,5,7,0,9,0,10,6,2] [] Required := by
  refine priced 5000 [(769,p 0x1b2d49264a0e21061e68841842082102),(385,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step135014 : Forces 14 118 14 [1,3,0,11,0,5,7,0,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step135015 : Forces 14 118 14 [1,3,13,11,0,5,7,0,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135016 : Forces 14 118 14 [1,3,0,11,13,5,7,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step161874 : Forces 14 118 15 [1,3,0,11,0,5,7,13,9,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161875 : Forces 14 118 15 [1,3,14,11,0,5,7,13,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step161876 : Forces 14 118 15 [1,3,0,11,14,5,7,13,9,0,10,6,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step161877 : Forces 14 118 15 [1,3,0,11,0,5,7,13,9,14,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step135017 : Forces 14 118 14 [1,3,0,11,0,5,7,13,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step161874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161875⟩, True.intro⟩, step161876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135018 : Forces 14 118 14 [1,3,0,11,0,5,7,0,9,13,10,6,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step90938 : Forces 14 118 13 [1,3,0,11,0,5,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step135014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135015⟩, True.intro⟩, step135016⟩, True.intro⟩, True.intro⟩, step135017⟩, True.intro⟩, step135018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51971 : Forces 14 118 12 [1,3,0,11,0,5,7,0,9,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step90938
  decide +kernel

theorem step51972 : Forces 14 118 12 [1,3,0,0,11,5,7,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step51973 : Forces 14 118 12 [1,3,0,0,0,5,7,11,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step51974 : Forces 14 118 12 [1,3,0,0,0,5,7,0,9,11,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step28200 : Forces 14 118 11 [1,3,0,0,0,5,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step51969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51970⟩, step51971⟩, step51972⟩, True.intro⟩, True.intro⟩, step51973⟩, True.intro⟩, step51974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14933 : Forces 14 118 10 [1,3,0,0,0,5,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step28194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28195⟩, step28196⟩, step28197⟩, True.intro⟩, True.intro⟩, step28198⟩, True.intro⟩, step28199⟩, step28200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28201 : Forces 14 118 11 [1,3,0,0,0,5,7,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step28202 : Forces 14 118 11 [1,3,10,0,0,5,7,0,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step51975 : Forces 14 118 12 [1,3,0,10,0,5,7,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51976 : Forces 14 118 12 [1,3,11,10,0,5,7,0,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8aaa4a0e21061e3148),(834,p 0x6cd5a8aa6420e21061e3148),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step51977 : Forces 14 118 12 [1,3,0,10,11,5,7,0,0,9,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46d7290714830941442083c618830c2),(1,p 0x1b356a2ea928388418420a24418820c2),(1,p 0xd9ab5174c941c420c24418820c2),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step135019 : Forces 14 118 14 [1,3,0,10,0,5,7,11,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step135020 : Forces 14 118 14 [1,3,13,10,0,5,7,11,0,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step135021 : Forces 14 118 14 [1,3,0,10,13,5,7,11,0,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step135022 : Forces 14 118 14 [1,3,0,10,0,5,7,11,13,9,0,6,2] [] Required := by
  refine priced 9997 [(185,p 0x6cd5a86ad22d6826414834618830c2),(371,p 0x366ad42d6922394824418820c2),(925,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step135023 : Forces 14 118 14 [1,3,0,10,0,5,7,11,0,9,13,6,2] [] Required := by
  refine priced 10002 [(833,p 0x5ca4a04a4e252622394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step90939 : Forces 14 118 13 [1,3,0,10,0,5,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step135019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135020⟩, True.intro⟩, step135021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135022⟩, True.intro⟩, step135023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51978 : Forces 14 118 12 [1,3,0,10,0,5,7,11,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90939
  decide +kernel

theorem step135024 : Forces 14 118 14 [1,3,0,10,0,5,7,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step161878 : Forces 14 118 15 [1,3,13,10,0,5,7,0,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step161879 : Forces 14 118 15 [1,3,13,10,14,5,7,0,11,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step161880 : Forces 14 118 15 [1,3,13,10,0,5,7,14,11,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step161881 : Forces 14 118 15 [1,3,13,10,0,5,7,0,11,9,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step135025 : Forces 14 118 14 [1,3,13,10,0,5,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step161878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161879⟩, True.intro⟩, True.intro⟩, step161880⟩, True.intro⟩, True.intro⟩, step161881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161882 : Forces 14 118 15 [1,3,0,10,13,5,7,0,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step161883 : Forces 14 118 15 [1,3,14,10,13,5,7,0,11,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step161884 : Forces 14 118 15 [1,3,0,10,13,5,7,14,11,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step161885 : Forces 14 118 15 [1,3,0,10,13,5,7,0,11,9,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step135026 : Forces 14 118 14 [1,3,0,10,13,5,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step161882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161884⟩, True.intro⟩, True.intro⟩, step161885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135027 : Forces 14 118 14 [1,3,0,10,0,5,7,13,11,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step135028 : Forces 14 118 14 [1,3,0,10,0,5,7,0,11,9,13,6,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step90940 : Forces 14 118 13 [1,3,0,10,0,5,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step135024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135025⟩, True.intro⟩, step135026⟩, True.intro⟩, True.intro⟩, step135027⟩, True.intro⟩, True.intro⟩, step135028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51979 : Forces 14 118 12 [1,3,0,10,0,5,7,0,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90940
  decide +kernel

theorem step51980 : Forces 14 118 12 [1,3,0,10,0,5,7,0,0,9,11,6,2] [] Required := by
  refine priced 10002 [(333,p 0xdaa4a0e250622394824418820c2),(334,p 0xbaa4a0e250622394824418820c2),(333,p 0xbaa4a0e21061e394824418820c2),(667,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step28203 : Forces 14 118 11 [1,3,0,10,0,5,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step51975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51976⟩, True.intro⟩, step51977⟩, True.intro⟩, True.intro⟩, step51978⟩, step51979⟩, True.intro⟩, step51980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51981 : Forces 14 118 12 [1,3,0,0,10,5,7,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step51982 : Forces 14 118 12 [1,3,11,0,10,5,7,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51983 : Forces 14 118 12 [1,3,0,11,10,5,7,0,0,9,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46d7290714830941442083c618830c2),(1,p 0x1b356a2ea928388418420a24418820c2),(1,p 0xd9ab5174c941c420c24418820c2),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step51984 : Forces 14 118 12 [1,3,0,0,10,5,7,11,0,9,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0524e29261292913c618830c2),(357,p 0x1b356a2a5250252712930f24418820c2),(1072,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step135029 : Forces 14 118 14 [1,3,0,0,10,5,7,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step135030 : Forces 14 118 14 [1,3,13,0,10,5,7,0,11,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step161886 : Forces 14 118 15 [1,3,0,13,10,5,7,0,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step161887 : Forces 14 118 15 [1,3,14,13,10,5,7,0,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a)] ?_
  decide +kernel

theorem step161888 : Forces 14 118 15 [1,3,0,13,10,5,7,14,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step161889 : Forces 14 118 15 [1,3,0,13,10,5,7,0,11,9,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step135031 : Forces 14 118 14 [1,3,0,13,10,5,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step161886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161888⟩, True.intro⟩, True.intro⟩, step161889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135032 : Forces 14 118 14 [1,3,0,0,10,5,7,13,11,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step135033 : Forces 14 118 14 [1,3,0,0,10,5,7,0,11,9,13,6,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step90941 : Forces 14 118 13 [1,3,0,0,10,5,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step135029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135030⟩, step135031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135032⟩, True.intro⟩, True.intro⟩, step135033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51985 : Forces 14 118 12 [1,3,0,0,10,5,7,0,11,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90941
  decide +kernel

theorem step51986 : Forces 14 118 12 [1,3,0,0,10,5,7,0,0,9,11,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x553210710830d1c318818c2),(1666,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step28204 : Forces 14 118 11 [1,3,0,0,10,5,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step51981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51982⟩, step51983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51984⟩, step51985⟩, True.intro⟩, step51986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28205 : Forces 14 118 11 [1,3,0,0,0,5,7,10,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step51987 : Forces 14 118 12 [1,3,0,0,0,5,7,0,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step51988 : Forces 14 118 12 [1,3,11,0,0,5,7,0,10,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step135034 : Forces 14 118 14 [1,3,0,11,0,5,7,0,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step161890 : Forces 14 118 15 [1,3,13,11,0,5,7,0,10,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step161891 : Forces 14 118 15 [1,3,13,11,14,5,7,0,10,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step161892 : Forces 14 118 15 [1,3,13,11,0,5,7,14,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step161893 : Forces 14 118 15 [1,3,13,11,0,5,7,0,10,9,14,6,2] [] Required := by
  refine priced 10 [(1,p 0x2a4a0e21061e3148),(1,p 0x26420e21061e3148)] ?_
  decide +kernel

theorem step135035 : Forces 14 118 14 [1,3,13,11,0,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step161890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161891⟩, True.intro⟩, True.intro⟩, step161892⟩, True.intro⟩, True.intro⟩, step161893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161894 : Forces 14 118 15 [1,3,0,11,13,5,7,0,10,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step161895 : Forces 14 118 15 [1,3,14,11,13,5,7,0,10,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step161896 : Forces 14 118 15 [1,3,0,11,13,5,7,14,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step161897 : Forces 14 118 15 [1,3,0,11,13,5,7,0,10,9,14,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step135036 : Forces 14 118 14 [1,3,0,11,13,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step161894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161896⟩, True.intro⟩, True.intro⟩, step161897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161898 : Forces 14 118 15 [1,3,0,11,0,5,7,13,10,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step161899 : Forces 14 118 15 [1,3,14,11,0,5,7,13,10,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step161900 : Forces 14 118 15 [1,3,0,11,14,5,7,13,10,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step161901 : Forces 14 118 15 [1,3,0,11,0,5,7,13,10,9,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step135037 : Forces 14 118 14 [1,3,0,11,0,5,7,13,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step161898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161899⟩, True.intro⟩, step161900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135038 : Forces 14 118 14 [1,3,0,11,0,5,7,0,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step90942 : Forces 14 118 13 [1,3,0,11,0,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step135034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135035⟩, True.intro⟩, step135036⟩, True.intro⟩, True.intro⟩, step135037⟩, True.intro⟩, True.intro⟩, step135038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51989 : Forces 14 118 12 [1,3,0,11,0,5,7,0,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90942
  decide +kernel

theorem step135039 : Forces 14 118 14 [1,3,0,0,11,5,7,0,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step135040 : Forces 14 118 14 [1,3,13,0,11,5,7,0,10,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step161902 : Forces 14 118 15 [1,3,0,13,11,5,7,0,10,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step161903 : Forces 14 118 15 [1,3,14,13,11,5,7,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a)] ?_
  decide +kernel

theorem step161904 : Forces 14 118 15 [1,3,0,13,11,5,7,14,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step161905 : Forces 14 118 15 [1,3,0,13,11,5,7,0,10,9,14,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step135041 : Forces 14 118 14 [1,3,0,13,11,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step161902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161904⟩, True.intro⟩, True.intro⟩, step161905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135042 : Forces 14 118 14 [1,3,0,0,11,5,7,13,10,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step135043 : Forces 14 118 14 [1,3,0,0,11,5,7,0,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step90943 : Forces 14 118 13 [1,3,0,0,11,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step135039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135040⟩, step135041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135042⟩, True.intro⟩, True.intro⟩, step135043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51990 : Forces 14 118 12 [1,3,0,0,11,5,7,0,10,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step90943
  decide +kernel

theorem step51991 : Forces 14 118 12 [1,3,0,0,0,5,7,11,10,9,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a85ad244f2c418820c2),(740,p 0x6cd5a85ad244d24418820c2),(185,p 0x365ad43cb24418820c2),(186,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step51992 : Forces 14 118 12 [1,3,0,0,0,5,7,0,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28206 : Forces 14 118 11 [1,3,0,0,0,5,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step51987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51988⟩, step51989⟩, step51990⟩, True.intro⟩, True.intro⟩, step51991⟩, True.intro⟩, True.intro⟩, step51992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28207 : Forces 14 118 11 [1,3,0,0,0,5,7,0,0,9,10,6,2] [] Required := by
  refine priced 10001 [(244,p 0x1b5ca41c520c44f24418820c2),(244,p 0x1754941c420c3cd24418820c2),(894,p 0x174c841c420c3cd24418820c2),(244,p 0x174c841c420c3cd1c318818c2),(81,p 0x154c841c420c3cd1c318818c2),(244,p 0x154c841c420c3cb1c318818c2),(82,p 0x4a52)] ?_
  decide +kernel

theorem step14934 : Forces 14 118 10 [1,3,0,0,0,5,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28202⟩, step28203⟩, step28204⟩, True.intro⟩, True.intro⟩, step28205⟩, step28206⟩, True.intro⟩, step28207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28208 : Forces 14 118 11 [1,3,0,0,0,5,7,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c4a0c44f34518828c2),(2,p 0x6d554941c420c3cd24418820c2),(2,p 0x2a9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step28209 : Forces 14 118 11 [1,3,10,0,0,5,7,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step28210 : Forces 14 118 11 [1,3,0,10,0,5,7,0,0,0,9,6,2] [] Required := by
  refine priced 10002 [(417,p 0x36baa4a0e250622394824418820c2),(416,p 0x36ba64a0e25061e394824418820c2),(417,p 0x36ba64a0e21061e394824418820c2),(417,p 0x36aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28211 : Forces 14 118 11 [1,3,0,0,10,5,7,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step28212 : Forces 14 118 11 [1,3,0,0,0,5,7,10,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step51993 : Forces 14 118 12 [1,3,0,0,0,5,7,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step51994 : Forces 14 118 12 [1,3,11,0,0,5,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step51995 : Forces 14 118 12 [1,3,0,11,0,5,7,0,10,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step51996 : Forces 14 118 12 [1,3,0,0,11,5,7,0,10,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step51997 : Forces 14 118 12 [1,3,0,0,0,5,7,11,10,0,9,6,2] [] Required := by
  refine priced 16 [(2,p 0x6cb524529044d24418820c2),(1,p 0x52943491c318818c2),(1,p 0xa52869218c6)] ?_
  decide +kernel

theorem step51998 : Forces 14 118 12 [1,3,0,0,0,5,7,0,10,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step28213 : Forces 14 118 11 [1,3,0,0,0,5,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step51993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51994⟩, step51995⟩, step51996⟩, True.intro⟩, True.intro⟩, step51997⟩, True.intro⟩, step51998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28214 : Forces 14 118 11 [1,3,0,0,0,5,7,0,0,10,9,6,2] [] Required := by
  refine priced 10001 [(244,p 0x1b5ca41c520c44f24418820c2),(244,p 0x1754941c420c3cd24418820c2),(894,p 0x174c841c420c3cd24418820c2),(244,p 0x174c841c420c3cd1c318818c2),(81,p 0x154c841c420c3cd1c318818c2),(244,p 0x154c841c420c3cb1c318818c2),(82,p 0x4a52)] ?_
  decide +kernel

theorem step14935 : Forces 14 118 10 [1,3,0,0,0,5,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step28208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28209⟩, step28210⟩, step28211⟩, True.intro⟩, True.intro⟩, step28212⟩, step28213⟩, step28214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14936 : Forces 14 118 10 [1,3,0,0,0,5,0,7,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
