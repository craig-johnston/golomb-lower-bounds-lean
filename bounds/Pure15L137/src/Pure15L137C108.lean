import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11205 : Forces 15 137 12 [1,3,10,0,0,6,0,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step11206 : Forces 15 137 12 [1,3,10,11,0,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d5cb4a0992731118a40c51862883142),(4,p 0x1d398b2eb94941320e61e3148),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step20854 : Forces 15 137 13 [1,3,10,0,11,6,0,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step20855 : Forces 15 137 13 [1,3,10,12,11,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step20856 : Forces 15 137 13 [1,3,10,0,11,6,12,8,0,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63185494a42108)] ?_
  decide +kernel

theorem step38956 : Forces 15 137 16 [1,3,10,0,11,6,0,8,12,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step38957 : Forces 15 137 16 [1,3,10,15,11,6,0,8,12,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38958 : Forces 15 137 16 [1,3,10,0,11,6,15,8,12,0,9,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cc59d314916a40a51c78c41862083102),(370,p 0x1cc60a5282108),(1482,p 0xc6305294)] ?_
  decide +kernel

theorem step38959 : Forces 15 137 16 [1,3,10,0,11,6,0,8,12,15,9,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x1d398b1cc50c624a92730939478c41862083102),(435,p 0xe9cc58e628992730839468c41852082902),(1739,p 0xc63039ce)] ?_
  decide +kernel

theorem step38960 : Forces 15 137 16 [1,3,10,0,11,6,0,8,12,0,9,15,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step36184 : Forces 15 137 15 [1,3,10,0,11,6,0,8,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step38956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38957⟩, True.intro⟩, True.intro⟩, step38958⟩, True.intro⟩, True.intro⟩, step38959⟩, True.intro⟩, step38960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30563 : Forces 15 137 14 [1,3,10,0,11,6,0,8,12,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36184
  decide +kernel

theorem step20857 : Forces 15 137 13 [1,3,10,0,11,6,0,8,12,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30563
  decide +kernel

theorem step20858 : Forces 15 137 13 [1,3,10,0,11,6,0,8,0,12,9,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x74e62c731464b4a0a92730839478c41862083102),(2308,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step20859 : Forces 15 137 13 [1,3,10,0,11,6,0,8,0,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11207 : Forces 15 137 12 [1,3,10,0,11,6,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step20854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20855⟩, True.intro⟩, True.intro⟩, step20856⟩, True.intro⟩, step20857⟩, step20858⟩, True.intro⟩, step20859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20860 : Forces 15 137 13 [1,3,10,0,0,6,11,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step20861 : Forces 15 137 13 [1,3,10,12,0,6,11,8,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step20862 : Forces 15 137 13 [1,3,10,0,12,6,11,8,0,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63185494a42108)] ?_
  decide +kernel

theorem step20863 : Forces 15 137 13 [1,3,10,0,0,6,11,8,12,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step38961 : Forces 15 137 16 [1,3,10,0,0,6,11,8,0,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step38962 : Forces 15 137 16 [1,3,10,15,0,6,11,8,0,12,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step38963 : Forces 15 137 16 [1,3,10,0,15,6,11,8,0,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step40758 : Forces 15 137 17 [1,3,10,0,0,6,11,8,15,12,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e62c731431892278c41852082902),(2,p 0x1d398b1e68841842082102),(2,p 0x398c1a2108)] ?_
  decide +kernel

theorem step40759 : Forces 15 137 17 [1,3,10,16,0,6,11,8,15,12,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b1e2948),(3333,p 0x294a)] ?_
  decide +kernel

theorem step42467 : Forces 15 137 19 [1,3,10,0,16,6,11,8,15,12,9,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42468 : Forces 15 137 19 [1,3,10,18,16,6,11,8,15,12,9,0,5,2] [] Required := by
  refine collision 2 5 7 11 44 ?_
  decide +kernel

theorem step42469 : Forces 15 137 19 [1,3,10,0,16,6,11,8,15,12,9,18,5,2] [] Required := by
  refine collision 5 8 11 14 25 ?_
  decide +kernel

theorem step42153 : Forces 15 137 18 [1,3,10,0,16,6,11,8,15,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step42467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40760 : Forces 15 137 17 [1,3,10,0,16,6,11,8,15,12,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step42153
  decide +kernel

theorem step40761 : Forces 15 137 17 [1,3,10,0,0,6,11,8,15,12,9,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38964 : Forces 15 137 16 [1,3,10,0,0,6,11,8,15,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step40758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40759⟩, step40760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38965 : Forces 15 137 16 [1,3,10,0,0,6,11,8,0,12,9,15,5,2] [] Required := by
  refine priced 10001 [(417,p 0x5cb4a04a4e25262268c41852082902),(833,p 0x1729281e68841842082102),(833,p 0x1525281a2108)] ?_
  decide +kernel

theorem step36185 : Forces 15 137 15 [1,3,10,0,0,6,11,8,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step38961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38962⟩, step38963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38964⟩, True.intro⟩, True.intro⟩, step38965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30564 : Forces 15 137 14 [1,3,10,0,0,6,11,8,0,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36185
  decide +kernel

theorem step20864 : Forces 15 137 13 [1,3,10,0,0,6,11,8,0,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30564
  decide +kernel

theorem step20865 : Forces 15 137 13 [1,3,10,0,0,6,11,8,0,0,9,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step11208 : Forces 15 137 12 [1,3,10,0,0,6,11,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step20860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20861⟩, step20862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20863⟩, step20864⟩, True.intro⟩, step20865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20866 : Forces 15 137 13 [1,3,10,0,0,6,0,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step20867 : Forces 15 137 13 [1,3,10,12,0,6,0,8,11,0,9,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step38966 : Forces 15 137 16 [1,3,10,0,12,6,0,8,11,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step38967 : Forces 15 137 16 [1,3,10,15,12,6,0,8,11,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step40762 : Forces 15 137 17 [1,3,10,0,12,6,15,8,11,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40763 : Forces 15 137 17 [1,3,10,16,12,6,15,8,11,0,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step42154 : Forces 15 137 18 [1,3,10,0,12,6,15,8,11,16,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42155 : Forces 15 137 18 [1,3,10,17,12,6,15,8,11,16,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 27 ?_
  decide +kernel

theorem step42156 : Forces 15 137 18 [1,3,10,0,12,6,15,8,11,16,9,17,5,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step40764 : Forces 15 137 17 [1,3,10,0,12,6,15,8,11,16,9,0,5,2] [] Required := by
  refine splitGap ?_ step42154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40765 : Forces 15 137 17 [1,3,10,0,12,6,15,8,11,0,9,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step38968 : Forces 15 137 16 [1,3,10,0,12,6,15,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step40762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40764⟩, True.intro⟩, step40765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40766 : Forces 15 137 17 [1,3,10,0,12,6,0,8,11,15,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40767 : Forces 15 137 17 [1,3,10,16,12,6,0,8,11,15,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step40768 : Forces 15 137 17 [1,3,10,0,12,6,16,8,11,15,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step42157 : Forces 15 137 18 [1,3,10,0,12,6,0,8,11,15,9,16,5,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step42158 : Forces 15 137 18 [1,3,10,17,12,6,0,8,11,15,9,16,5,2] [] Required := by
  refine collision 1 4 10 13 30 ?_
  decide +kernel

theorem step42159 : Forces 15 137 18 [1,3,10,0,12,6,17,8,11,15,9,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step40769 : Forces 15 137 17 [1,3,10,0,12,6,0,8,11,15,9,16,5,2] [] Required := by
  refine splitGap ?_ step42157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42158⟩, True.intro⟩, True.intro⟩, step42159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38969 : Forces 15 137 16 [1,3,10,0,12,6,0,8,11,15,9,0,5,2] [] Required := by
  refine splitGap ?_ step40766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40767⟩, True.intro⟩, True.intro⟩, step40768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40770 : Forces 15 137 17 [1,3,10,0,12,6,0,8,11,0,9,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe98a48b520a92730839478c41852082902),(2,p 0xb96a48a520990730739468841842082102),(2,p 0x2a52924473982108)] ?_
  decide +kernel

theorem step40771 : Forces 15 137 17 [1,3,10,16,12,6,0,8,11,0,9,15,5,2] [] Required := by
  refine collision 1 4 10 13 29 ?_
  decide +kernel

theorem step40772 : Forces 15 137 17 [1,3,10,0,12,6,16,8,11,0,9,15,5,2] [] Required := by
  refine collision 5 7 11 14 22 ?_
  decide +kernel

theorem step42160 : Forces 15 137 18 [1,3,10,0,12,6,0,8,11,16,9,15,5,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step42161 : Forces 15 137 18 [1,3,10,17,12,6,0,8,11,16,9,15,5,2] [] Required := by
  refine collision 0 4 10 14 31 ?_
  decide +kernel

theorem step42162 : Forces 15 137 18 [1,3,10,0,12,6,17,8,11,16,9,15,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step40773 : Forces 15 137 17 [1,3,10,0,12,6,0,8,11,16,9,15,5,2] [] Required := by
  refine splitGap ?_ step42160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42161⟩, True.intro⟩, True.intro⟩, step42162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38970 : Forces 15 137 16 [1,3,10,0,12,6,0,8,11,0,9,15,5,2] [] Required := by
  refine splitGap ?_ step40770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40771⟩, True.intro⟩, True.intro⟩, step40772⟩, True.intro⟩, True.intro⟩, step40773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36186 : Forces 15 137 15 [1,3,10,0,12,6,0,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step38966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38967⟩, True.intro⟩, True.intro⟩, step38968⟩, True.intro⟩, True.intro⟩, step38969⟩, True.intro⟩, step38970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30565 : Forces 15 137 14 [1,3,10,0,12,6,0,8,11,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36186
  decide +kernel

theorem step20868 : Forces 15 137 13 [1,3,10,0,12,6,0,8,11,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30565
  decide +kernel

theorem step20869 : Forces 15 137 13 [1,3,10,0,0,6,12,8,11,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9229481e68841842082102),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step38971 : Forces 15 137 16 [1,3,10,0,0,6,0,8,11,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c49524e62278c41852082902),(2,p 0xe9cc59320e61e68841842082102),(2,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step38972 : Forces 15 137 16 [1,3,10,15,0,6,0,8,11,12,9,0,5,2] [] Required := by
  refine priced 10005 [(426,p 0x1d398b1cc50c624a9473111ca40c51862883142),(638,p 0x3a7316318a2649cc3c62902946),(213,p 0xe9cc59120e61a2948)] ?_
  decide +kernel

theorem step38973 : Forces 15 137 16 [1,3,10,0,15,6,0,8,11,12,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step38974 : Forces 15 137 16 [1,3,10,0,0,6,15,8,11,12,9,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step38975 : Forces 15 137 16 [1,3,10,0,0,6,0,8,11,12,9,15,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step36187 : Forces 15 137 15 [1,3,10,0,0,6,0,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step38971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38972⟩, step38973⟩, True.intro⟩, step38974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30566 : Forces 15 137 14 [1,3,10,0,0,6,0,8,11,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36187
  decide +kernel

theorem step20870 : Forces 15 137 13 [1,3,10,0,0,6,0,8,11,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30566
  decide +kernel

theorem step20871 : Forces 15 137 13 [1,3,10,0,0,6,0,8,11,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11209 : Forces 15 137 12 [1,3,10,0,0,6,0,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step20866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20867⟩, step20868⟩, True.intro⟩, step20869⟩, True.intro⟩, True.intro⟩, step20870⟩, True.intro⟩, step20871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20872 : Forces 15 137 13 [1,3,10,0,0,6,0,8,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step20873 : Forces 15 137 13 [1,3,10,12,0,6,0,8,0,11,9,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x74e62c73145cb4a0a9473111ca40c51862883142),(435,p 0x74e62cb94941120e61a3148),(869,p 0x74c62ca94941120e61a2948)] ?_
  decide +kernel

theorem step38976 : Forces 15 137 16 [1,3,10,0,12,6,0,8,0,11,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step38977 : Forces 15 137 16 [1,3,10,15,12,6,0,8,0,11,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step40774 : Forces 15 137 17 [1,3,10,0,12,6,15,8,0,11,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d2814938949878c41852082902),(2,p 0x74e62cb94940949c68841842082102),(2,p 0x73185494a02108)] ?_
  decide +kernel

theorem step40775 : Forces 15 137 17 [1,3,10,16,12,6,15,8,0,11,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step42163 : Forces 15 137 18 [1,3,10,0,12,6,15,8,16,11,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42164 : Forces 15 137 18 [1,3,10,17,12,6,15,8,16,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 27 ?_
  decide +kernel

theorem step42165 : Forces 15 137 18 [1,3,10,0,12,6,15,8,16,11,9,17,5,2] [] Required := by
  refine collision 7 9 11 14 24 ?_
  decide +kernel

theorem step40776 : Forces 15 137 17 [1,3,10,0,12,6,15,8,16,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step42163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40777 : Forces 15 137 17 [1,3,10,0,12,6,15,8,0,11,9,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step38978 : Forces 15 137 16 [1,3,10,0,12,6,15,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step40774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40776⟩, True.intro⟩, True.intro⟩, step40777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40778 : Forces 15 137 17 [1,3,10,0,12,6,0,8,15,11,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624a92730839478c41852082902),(2,p 0x74e62c990730739468841842082102),(2,p 0x73184473982108)] ?_
  decide +kernel

theorem step40779 : Forces 15 137 17 [1,3,10,16,12,6,0,8,15,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step40780 : Forces 15 137 17 [1,3,10,0,12,6,16,8,15,11,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step40781 : Forces 15 137 17 [1,3,10,0,12,6,0,8,15,11,9,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38979 : Forces 15 137 16 [1,3,10,0,12,6,0,8,15,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step40778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40779⟩, True.intro⟩, True.intro⟩, step40780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38980 : Forces 15 137 16 [1,3,10,0,12,6,0,8,0,11,9,15,5,2] [] Required := by
  refine collision 9 11 11 13 20 ?_
  decide +kernel

theorem step36188 : Forces 15 137 15 [1,3,10,0,12,6,0,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step38976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38977⟩, True.intro⟩, True.intro⟩, step38978⟩, True.intro⟩, step38979⟩, True.intro⟩, True.intro⟩, step38980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30567 : Forces 15 137 14 [1,3,10,0,12,6,0,8,0,11,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36188
  decide +kernel

theorem step20874 : Forces 15 137 13 [1,3,10,0,12,6,0,8,0,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30567
  decide +kernel

theorem step20875 : Forces 15 137 13 [1,3,10,0,0,6,12,8,0,11,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step20876 : Forces 15 137 13 [1,3,10,0,0,6,0,8,12,11,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20877 : Forces 15 137 13 [1,3,10,0,0,6,0,8,0,11,9,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step11210 : Forces 15 137 12 [1,3,10,0,0,6,0,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step20872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20873⟩, step20874⟩, True.intro⟩, step20875⟩, True.intro⟩, step20876⟩, True.intro⟩, True.intro⟩, step20877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11211 : Forces 15 137 12 [1,3,10,0,0,6,0,8,0,0,9,11,5,2] [] Required := by
  refine priced 10000 [(294,p 0x36b94941120e61e68841842082102),(588,p 0x32a92941120e61e68841842082102),(294,p 0x32a92941120e61a68841842082102),(1471,p 0x2aa9294111ce61a2108),(1471,p 0x152529162108)] ?_
  decide +kernel

theorem step5003 : Forces 15 137 11 [1,3,10,0,0,6,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step11205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11206⟩, step11207⟩, True.intro⟩, step11208⟩, True.intro⟩, step11209⟩, step11210⟩, True.intro⟩, step11211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5004 : Forces 15 137 11 [1,3,0,10,0,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x1d398b3ae98941728e626414834618830c2),(1,p 0x1d398b3ac96941524e622394834618830c2),(2,p 0x1d398b3ab96941524e622394834518828c2),(3,p 0x1d398b32b94941320e61e314824418820c2),(3,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step11212 : Forces 15 137 12 [1,3,0,0,10,6,0,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20878 : Forces 15 137 13 [1,3,11,0,10,6,0,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step20879 : Forces 15 137 13 [1,3,11,12,10,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step20880 : Forces 15 137 13 [1,3,11,0,10,6,12,8,0,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63185494a42108)] ?_
  decide +kernel

theorem step30568 : Forces 15 137 14 [1,3,11,0,10,6,0,8,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30569 : Forces 15 137 14 [1,3,11,13,10,6,0,8,12,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step30570 : Forces 15 137 14 [1,3,11,0,10,6,13,8,12,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1d398b3a6a922d4816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102),(645,p 0xc6305294)] ?_
  decide +kernel

theorem step30571 : Forces 15 137 14 [1,3,11,0,10,6,0,8,12,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step30572 : Forces 15 137 14 [1,3,11,0,10,6,0,8,12,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step20881 : Forces 15 137 13 [1,3,11,0,10,6,0,8,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30569⟩, True.intro⟩, True.intro⟩, step30570⟩, True.intro⟩, True.intro⟩, step30571⟩, True.intro⟩, step30572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20882 : Forces 15 137 13 [1,3,11,0,10,6,0,8,0,12,9,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x74e62c731464b4a0a92730839478c41862083102),(2308,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step20883 : Forces 15 137 13 [1,3,11,0,10,6,0,8,0,0,9,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x2ea9294111ce6162106)] ?_
  decide +kernel

theorem step11213 : Forces 15 137 12 [1,3,11,0,10,6,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step20878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20879⟩, True.intro⟩, True.intro⟩, step20880⟩, True.intro⟩, step20881⟩, step20882⟩, True.intro⟩, step20883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11214 : Forces 15 137 12 [1,3,0,11,10,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc59d64b4a0a92730939441c834618830c2),(454,p 0xe9cc59d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step11215 : Forces 15 137 12 [1,3,0,0,10,6,11,8,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(95,p 0xe9cc59d74c4a05a4e2d261492913c718838c2),(286,p 0xe9cc59d5cb4a0524e292612929134618830c2),(667,p 0x3a7316657292812938d24418820c2),(381,p 0x1d318b2ea9294091c318818c2)] ?_
  decide +kernel

theorem step20884 : Forces 15 137 13 [1,3,0,0,10,6,0,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20885 : Forces 15 137 13 [1,3,12,0,10,6,0,8,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step20886 : Forces 15 137 13 [1,3,0,12,10,6,0,8,11,0,9,0,5,2] [] Required := by
  refine priced 10000 [(341,p 0x74e62ce98a48b520a94730939441c834618830c2),(114,p 0x74e62ce98a48b520a92730839439c834618830c2),(340,p 0x74e62ce98a48b520a92730839439c834518828c2),(114,p 0x74e62cd96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step20887 : Forces 15 137 13 [1,3,0,0,10,6,12,8,11,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xe9cc5972d4914a40d24418820c2)] ?_
  decide +kernel

theorem step20888 : Forces 15 137 13 [1,3,0,0,10,6,0,8,11,12,9,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20889 : Forces 15 137 13 [1,3,0,0,10,6,0,8,11,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11216 : Forces 15 137 12 [1,3,0,0,10,6,0,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step20884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20885⟩, step20886⟩, True.intro⟩, True.intro⟩, step20887⟩, True.intro⟩, True.intro⟩, step20888⟩, True.intro⟩, step20889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20890 : Forces 15 137 13 [1,3,0,0,10,6,0,8,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20891 : Forces 15 137 13 [1,3,12,0,10,6,0,8,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step20892 : Forces 15 137 13 [1,3,0,12,10,6,0,8,0,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20893 : Forces 15 137 13 [1,3,0,0,10,6,12,8,0,11,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step20894 : Forces 15 137 13 [1,3,0,0,10,6,0,8,12,11,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20895 : Forces 15 137 13 [1,3,0,0,10,6,0,8,0,11,9,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11217 : Forces 15 137 12 [1,3,0,0,10,6,0,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step20890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20891⟩, step20892⟩, True.intro⟩, True.intro⟩, step20893⟩, True.intro⟩, step20894⟩, True.intro⟩, True.intro⟩, step20895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11218 : Forces 15 137 12 [1,3,0,0,10,6,0,8,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step5005 : Forces 15 137 11 [1,3,0,0,10,6,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step11212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11213⟩, step11214⟩, True.intro⟩, True.intro⟩, step11215⟩, True.intro⟩, step11216⟩, step11217⟩, True.intro⟩, step11218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11219 : Forces 15 137 12 [1,3,0,0,0,6,10,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96940a49c4a4c44f34518828c2),(2,p 0xe9cc5975ca4a04a4e3cd24418820c2),(2,p 0xe630aaa4a503491c318818c2)] ?_
  decide +kernel

theorem step20896 : Forces 15 137 13 [1,3,11,0,0,6,10,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step20897 : Forces 15 137 13 [1,3,11,12,0,6,10,8,0,0,9,0,5,2] [] Required := by
  refine priced 4998 [(128,p 0x74e62ceae5a50292712931120a40c51862883142),(641,p 0x74e62cbae525025271e3148)] ?_
  decide +kernel

theorem step20898 : Forces 15 137 13 [1,3,11,0,12,6,10,8,0,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step20899 : Forces 15 137 13 [1,3,11,0,0,6,10,8,12,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x63182d4a1a2108)] ?_
  decide +kernel

theorem step30573 : Forces 15 137 14 [1,3,11,0,0,6,10,8,0,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step30574 : Forces 15 137 14 [1,3,11,13,0,6,10,8,0,12,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step30575 : Forces 15 137 14 [1,3,11,0,13,6,10,8,0,12,9,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x1cc6094a42108),(6667,p 0x94a42108)] ?_
  decide +kernel

theorem step30576 : Forces 15 137 14 [1,3,11,0,0,6,10,8,13,12,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step30577 : Forces 15 137 14 [1,3,11,0,0,6,10,8,0,12,9,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step20900 : Forces 15 137 13 [1,3,11,0,0,6,10,8,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step30573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30574⟩, step30575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30576⟩, True.intro⟩, True.intro⟩, step30577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20901 : Forces 15 137 13 [1,3,11,0,0,6,10,8,0,0,9,12,5,2] [] Required := by
  refine priced 2 [(1,p 0x5c94a46922106)] ?_
  decide +kernel

theorem step11220 : Forces 15 137 12 [1,3,11,0,0,6,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step20896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20897⟩, step20898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20899⟩, step20900⟩, True.intro⟩, step20901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11221 : Forces 15 137 12 [1,3,0,11,0,6,10,8,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0xe9cc59d5cb4a0524e252622414834618830c2),(714,p 0xe9cc5995ca4a04a4e252622314824418820c2),(477,p 0x74e62cbae525025271e314824418820c2)] ?_
  decide +kernel

theorem step11222 : Forces 15 137 12 [1,3,0,0,11,6,10,8,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(95,p 0xe9cc59d74c4a05a4e2d261492913c718838c2),(286,p 0xe9cc59d5cb4a0524e292612929134618830c2),(667,p 0x3a7316657292812938d24418820c2),(381,p 0x1d318b2ea9294091c318818c2)] ?_
  decide +kernel

theorem step11223 : Forces 15 137 12 [1,3,0,0,0,6,10,8,11,0,9,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step20902 : Forces 15 137 13 [1,3,0,0,0,6,10,8,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(2,p 0x3a73165ca4a04a4e3cd24418820c2),(2,p 0x398c2a4a503491c318818c2)] ?_
  decide +kernel

theorem step20903 : Forces 15 137 13 [1,3,12,0,0,6,10,8,0,11,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step20904 : Forces 15 137 13 [1,3,0,12,0,6,10,8,0,11,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step20905 : Forces 15 137 13 [1,3,0,0,12,6,10,8,0,11,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step20906 : Forces 15 137 13 [1,3,0,0,0,6,10,8,12,11,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step20907 : Forces 15 137 13 [1,3,0,0,0,6,10,8,0,11,9,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c4a4c44f34518828c2),(2,p 0x5ca4a04a4e3cd24418820c2),(2,p 0x2a4a503491c318818c2)] ?_
  decide +kernel

theorem step11224 : Forces 15 137 12 [1,3,0,0,0,6,10,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step20902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20903⟩, step20904⟩, step20905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20906⟩, True.intro⟩, True.intro⟩, step20907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11225 : Forces 15 137 12 [1,3,0,0,0,6,10,8,0,0,9,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step5006 : Forces 15 137 11 [1,3,0,0,0,6,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step11219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11220⟩, step11221⟩, step11222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11223⟩, step11224⟩, True.intro⟩, step11225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11226 : Forces 15 137 12 [1,3,0,0,0,6,0,8,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step20908 : Forces 15 137 13 [1,3,11,0,0,6,0,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step20909 : Forces 15 137 13 [1,3,11,12,0,6,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62ce96a48b520a92731118a40c51862883142),(857,p 0xe9cc5972d4914a41320e61e3148),(571,p 0xe98c5972d4914a41120e61a3148)] ?_
  decide +kernel

theorem step20910 : Forces 15 137 13 [1,3,11,0,12,6,0,8,10,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step20911 : Forces 15 137 13 [1,3,11,0,0,6,12,8,10,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step20912 : Forces 15 137 13 [1,3,11,0,0,6,0,8,10,12,9,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step20913 : Forces 15 137 13 [1,3,11,0,0,6,0,8,10,0,9,12,5,2] [] Required := by
  refine priced 5000 [(769,p 0x172d4914a41320e61e68841842082102),(385,p 0x2e52921ce71a2108)] ?_
  decide +kernel

theorem step11227 : Forces 15 137 12 [1,3,11,0,0,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step20908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20909⟩, step20910⟩, True.intro⟩, step20911⟩, True.intro⟩, True.intro⟩, step20912⟩, True.intro⟩, step20913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11228 : Forces 15 137 12 [1,3,0,11,0,6,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39491aa41728e626414834618830c2),(209,p 0xe9cc59d314916a41524e622394834618830c2),(833,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step20914 : Forces 15 137 13 [1,3,0,0,11,6,0,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step30578 : Forces 15 137 14 [1,3,12,0,11,6,0,8,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step30579 : Forces 15 137 14 [1,3,12,13,11,6,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step30580 : Forces 15 137 14 [1,3,12,0,11,6,13,8,10,0,9,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1d398b3a6a922d4816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102),(645,p 0xc6305294)] ?_
  decide +kernel

theorem step30581 : Forces 15 137 14 [1,3,12,0,11,6,0,8,10,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step30582 : Forces 15 137 14 [1,3,12,0,11,6,0,8,10,0,9,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step20915 : Forces 15 137 13 [1,3,12,0,11,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step30578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30579⟩, True.intro⟩, True.intro⟩, step30580⟩, True.intro⟩, True.intro⟩, step30581⟩, True.intro⟩, step30582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20916 : Forces 15 137 13 [1,3,0,12,11,6,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 9997 [(132,p 0x74e62ce9ca48c520a94730939441c834618830c2),(219,p 0x74e62ce9ca48c520a92730939441c834618830c2),(131,p 0x74e62ce98a48b520a92730939441c834618830c2),(44,p 0x74e62ce98a48b520992730839439c834618830c2),(614,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step20917 : Forces 15 137 13 [1,3,0,0,11,6,12,8,10,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step20918 : Forces 15 137 13 [1,3,0,0,11,6,0,8,10,12,9,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20919 : Forces 15 137 13 [1,3,0,0,11,6,0,8,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11229 : Forces 15 137 12 [1,3,0,0,11,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step20914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20915⟩, step20916⟩, True.intro⟩, True.intro⟩, step20917⟩, True.intro⟩, True.intro⟩, step20918⟩, True.intro⟩, step20919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11230 : Forces 15 137 12 [1,3,0,0,0,6,11,8,10,0,9,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step11231 : Forces 15 137 12 [1,3,0,0,0,6,0,8,10,11,9,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628731231882e51cc4cf34618830c2),(1,p 0x3a7316318a2649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step11232 : Forces 15 137 12 [1,3,0,0,0,6,0,8,10,0,9,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step5007 : Forces 15 137 11 [1,3,0,0,0,6,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step11226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11227⟩, step11228⟩, step11229⟩, True.intro⟩, step11230⟩, True.intro⟩, True.intro⟩, step11231⟩, True.intro⟩, step11232⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
