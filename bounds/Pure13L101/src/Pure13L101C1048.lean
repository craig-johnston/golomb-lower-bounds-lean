import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34343 : Forces 13 101 9 [1,0,3,0,0,6,0,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step132891 : Forces 13 101 11 [1,8,3,0,0,6,0,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step132892 : Forces 13 101 11 [1,8,3,10,0,6,0,0,4,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step376158 : Forces 13 101 14 [1,8,3,0,10,6,0,0,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step376159 : Forces 13 101 14 [1,8,3,13,10,6,0,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step417531 : Forces 13 101 15 [1,8,3,0,10,6,13,0,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417532 : Forces 13 101 15 [1,8,3,14,10,6,13,0,4,0,5,2] [] Required := by
  refine priced 10002 [(441,p 0x64c524c9283894184a0a),(147,p 0x32629264941c4a0c),(687,p 0x3262924c941c420c),(49,p 0x64c5244a10),(147,p 0x54a5244a10)] ?_
  decide +kernel

theorem step438192 : Forces 13 101 16 [1,8,3,0,10,6,13,14,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438193 : Forces 13 101 16 [1,8,3,15,10,6,13,14,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438194 : Forces 13 101 16 [1,8,3,0,10,6,13,14,4,15,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step417533 : Forces 13 101 15 [1,8,3,0,10,6,13,14,4,0,5,2] [] Required := by
  refine splitGap ?_ step438192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417534 : Forces 13 101 15 [1,8,3,0,10,6,13,0,4,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step376160 : Forces 13 101 14 [1,8,3,0,10,6,13,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step417531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417533⟩, True.intro⟩, step417534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417535 : Forces 13 101 15 [1,8,3,0,10,6,0,13,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417536 : Forces 13 101 15 [1,8,3,14,10,6,0,13,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438195 : Forces 13 101 16 [1,8,3,0,10,6,14,13,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438196 : Forces 13 101 16 [1,8,3,15,10,6,14,13,4,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step438197 : Forces 13 101 16 [1,8,3,0,10,6,14,13,4,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step417537 : Forces 13 101 15 [1,8,3,0,10,6,14,13,4,0,5,2] [] Required := by
  refine splitGap ?_ step438195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417538 : Forces 13 101 15 [1,8,3,0,10,6,0,13,4,14,5,2] [] Required := by
  refine priced 2 [(1,p 0xf1ce6122106)] ?_
  decide +kernel

theorem step376161 : Forces 13 101 14 [1,8,3,0,10,6,0,13,4,0,5,2] [] Required := by
  refine splitGap ?_ step417535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417536⟩, True.intro⟩, True.intro⟩, step417537⟩, True.intro⟩, True.intro⟩, step417538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376162 : Forces 13 101 14 [1,8,3,0,10,6,0,0,4,13,5,2] [] Required := by
  refine priced 2 [(1,p 0x4cf1ce6122106)] ?_
  decide +kernel

theorem step301501 : Forces 13 101 13 [1,8,3,0,10,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step376158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376159⟩, True.intro⟩, True.intro⟩, step376160⟩, step376161⟩, True.intro⟩, step376162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209215 : Forces 13 101 12 [1,8,3,0,10,6,0,0,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301501
  decide +kernel

theorem step132893 : Forces 13 101 11 [1,8,3,0,10,6,0,0,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209215
  decide +kernel

theorem step376163 : Forces 13 101 14 [1,8,3,0,0,6,10,0,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step376164 : Forces 13 101 14 [1,8,3,13,0,6,10,0,4,0,5,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step417539 : Forces 13 101 15 [1,8,3,0,13,6,10,0,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438198 : Forces 13 101 16 [1,8,3,14,13,6,10,0,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step438199 : Forces 13 101 16 [1,8,3,14,13,6,10,15,4,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step438200 : Forces 13 101 16 [1,8,3,14,13,6,10,0,4,15,5,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step417540 : Forces 13 101 15 [1,8,3,14,13,6,10,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step438198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438199⟩, True.intro⟩, step438200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438201 : Forces 13 101 16 [1,8,3,0,13,6,10,14,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438202 : Forces 13 101 16 [1,8,3,15,13,6,10,14,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438203 : Forces 13 101 16 [1,8,3,0,13,6,10,14,4,15,5,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step417541 : Forces 13 101 15 [1,8,3,0,13,6,10,14,4,0,5,2] [] Required := by
  refine splitGap ?_ step438201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417542 : Forces 13 101 15 [1,8,3,0,13,6,10,0,4,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step376165 : Forces 13 101 14 [1,8,3,0,13,6,10,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step417539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417541⟩, True.intro⟩, step417542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417543 : Forces 13 101 15 [1,8,3,0,0,6,10,13,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step417544 : Forces 13 101 15 [1,8,3,14,0,6,10,13,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438204 : Forces 13 101 16 [1,8,3,0,14,6,10,13,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438205 : Forces 13 101 16 [1,8,3,15,14,6,10,13,4,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step438206 : Forces 13 101 16 [1,8,3,0,14,6,10,13,4,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step417545 : Forces 13 101 15 [1,8,3,0,14,6,10,13,4,0,5,2] [] Required := by
  refine splitGap ?_ step438204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417546 : Forces 13 101 15 [1,8,3,0,0,6,10,13,4,14,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step376166 : Forces 13 101 14 [1,8,3,0,0,6,10,13,4,0,5,2] [] Required := by
  refine splitGap ?_ step417543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417544⟩, step417545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376167 : Forces 13 101 14 [1,8,3,0,0,6,10,0,4,13,5,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x4c841c6922106)] ?_
  decide +kernel

theorem step301502 : Forces 13 101 13 [1,8,3,0,0,6,10,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step376163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376164⟩, step376165⟩, True.intro⟩, True.intro⟩, step376166⟩, True.intro⟩, step376167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209216 : Forces 13 101 12 [1,8,3,0,0,6,10,0,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301502
  decide +kernel

theorem step132894 : Forces 13 101 11 [1,8,3,0,0,6,10,0,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209216
  decide +kernel

theorem step376168 : Forces 13 101 14 [1,8,3,0,0,6,0,10,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step376169 : Forces 13 101 14 [1,8,3,13,0,6,0,10,4,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step438207 : Forces 13 101 16 [1,8,3,0,13,6,0,10,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step438208 : Forces 13 101 16 [1,8,3,15,13,6,0,10,4,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step446448 : Forces 13 101 17 [1,8,3,0,13,6,15,10,4,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446449 : Forces 13 101 17 [1,8,3,16,13,6,15,10,4,0,5,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step446450 : Forces 13 101 17 [1,8,3,0,13,6,15,10,4,16,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step438209 : Forces 13 101 16 [1,8,3,0,13,6,15,10,4,0,5,2] [] Required := by
  refine splitGap ?_ step446448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438210 : Forces 13 101 16 [1,8,3,0,13,6,0,10,4,15,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step417547 : Forces 13 101 15 [1,8,3,0,13,6,0,10,4,0,5,2] [] Required := by
  refine splitGap ?_ step438207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438208⟩, True.intro⟩, True.intro⟩, step438209⟩, True.intro⟩, True.intro⟩, step438210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376170 : Forces 13 101 14 [1,8,3,0,13,6,0,10,4,0,5,2] [] Required := by
  refine advance 7 9 ?_ step417547
  decide +kernel

theorem step438211 : Forces 13 101 16 [1,8,3,0,0,6,13,10,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step438212 : Forces 13 101 16 [1,8,3,15,0,6,13,10,4,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step446451 : Forces 13 101 17 [1,8,3,0,15,6,13,10,4,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446452 : Forces 13 101 17 [1,8,3,16,15,6,13,10,4,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step446453 : Forces 13 101 17 [1,8,3,0,15,6,13,10,4,16,5,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step438213 : Forces 13 101 16 [1,8,3,0,15,6,13,10,4,0,5,2] [] Required := by
  refine splitGap ?_ step446451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438214 : Forces 13 101 16 [1,8,3,0,0,6,13,10,4,15,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step417548 : Forces 13 101 15 [1,8,3,0,0,6,13,10,4,0,5,2] [] Required := by
  refine splitGap ?_ step438211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438212⟩, step438213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376171 : Forces 13 101 14 [1,8,3,0,0,6,13,10,4,0,5,2] [] Required := by
  refine advance 7 9 ?_ step417548
  decide +kernel

theorem step376172 : Forces 13 101 14 [1,8,3,0,0,6,0,10,4,13,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x4473986922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step301503 : Forces 13 101 13 [1,8,3,0,0,6,0,10,4,0,5,2] [] Required := by
  refine splitGap ?_ step376168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376169⟩, step376170⟩, True.intro⟩, step376171⟩, True.intro⟩, True.intro⟩, step376172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209217 : Forces 13 101 12 [1,8,3,0,0,6,0,10,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301503
  decide +kernel

theorem step132895 : Forces 13 101 11 [1,8,3,0,0,6,0,10,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209217
  decide +kernel

theorem step132896 : Forces 13 101 11 [1,8,3,0,0,6,0,0,4,10,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x4cf1ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step73457 : Forces 13 101 10 [1,8,3,0,0,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step132891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132892⟩, step132893⟩, True.intro⟩, step132894⟩, step132895⟩, True.intro⟩, step132896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34344 : Forces 13 101 9 [1,8,3,0,0,6,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step73457
  decide +kernel

theorem step34345 : Forces 13 101 9 [1,0,3,8,0,6,0,0,4,0,5,2] [] Required := by
  refine priced 10002 [(345,p 0x32629265324e61e314818a3162882),(517,p 0x3262924d324e61e314818a3122082),(172,p 0x3262924d320e61e314814a3122082),(345,p 0x19314926990730f18a4122082),(173,p 0x19294926990730d14a4122082)] ?_
  decide +kernel

theorem step73458 : Forces 13 101 10 [1,0,3,0,8,6,0,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step209218 : Forces 13 101 12 [1,9,3,0,8,6,0,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step209219 : Forces 13 101 12 [1,9,3,11,8,6,0,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step438215 : Forces 13 101 16 [1,9,3,0,8,6,11,0,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438216 : Forces 13 101 16 [1,9,3,15,8,6,11,0,4,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x64c524c9283894184a0a),(417,p 0x64c5244a10)] ?_
  decide +kernel

theorem step446454 : Forces 13 101 17 [1,9,3,0,8,6,11,15,4,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446455 : Forces 13 101 17 [1,9,3,16,8,6,11,15,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step446456 : Forces 13 101 17 [1,9,3,0,8,6,11,15,4,16,5,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step438217 : Forces 13 101 16 [1,9,3,0,8,6,11,15,4,0,5,2] [] Required := by
  refine splitGap ?_ step446454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446457 : Forces 13 101 17 [1,9,3,0,8,6,11,0,4,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step446458 : Forces 13 101 17 [1,9,3,16,8,6,11,0,4,15,5,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step446459 : Forces 13 101 17 [1,9,3,0,8,6,11,16,4,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step438218 : Forces 13 101 16 [1,9,3,0,8,6,11,0,4,15,5,2] [] Required := by
  refine splitGap ?_ step446457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417549 : Forces 13 101 15 [1,9,3,0,8,6,11,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step438215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438217⟩, True.intro⟩, step438218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376173 : Forces 13 101 14 [1,9,3,0,8,6,11,0,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step417549
  decide +kernel

theorem step301504 : Forces 13 101 13 [1,9,3,0,8,6,11,0,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376173
  decide +kernel

theorem step209220 : Forces 13 101 12 [1,9,3,0,8,6,11,0,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301504
  decide +kernel

theorem step209221 : Forces 13 101 12 [1,9,3,0,8,6,0,11,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839468c41852082902),(1,p 0xa52839ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step209222 : Forces 13 101 12 [1,9,3,0,8,6,0,0,4,11,5,2] [] Required := by
  refine priced 9998 [(833,p 0x2a990730739468a41852082902),(2500,p 0x44739c2108),(2500,p 0x2239ce)] ?_
  decide +kernel

theorem step132897 : Forces 13 101 11 [1,9,3,0,8,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step209218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209219⟩, True.intro⟩, True.intro⟩, step209220⟩, step209221⟩, True.intro⟩, step209222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73459 : Forces 13 101 10 [1,9,3,0,8,6,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132897
  decide +kernel

theorem step73460 : Forces 13 101 10 [1,0,3,9,8,6,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step132898 : Forces 13 101 11 [1,0,3,0,8,6,9,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132899 : Forces 13 101 11 [1,10,3,0,8,6,9,0,4,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step132900 : Forces 13 101 11 [1,0,3,10,8,6,9,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132901 : Forces 13 101 11 [1,0,3,0,8,6,9,10,4,0,5,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step132902 : Forces 13 101 11 [1,0,3,0,8,6,9,0,4,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step73461 : Forces 13 101 10 [1,0,3,0,8,6,9,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step132898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132899⟩, True.intro⟩, step132900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132901⟩, True.intro⟩, step132902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73462 : Forces 13 101 10 [1,0,3,0,8,6,0,9,4,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73463 : Forces 13 101 10 [1,0,3,0,8,6,0,0,4,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step34346 : Forces 13 101 9 [1,0,3,0,8,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step73458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73459⟩, True.intro⟩, step73460⟩, True.intro⟩, True.intro⟩, step73461⟩, step73462⟩, True.intro⟩, step73463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73464 : Forces 13 101 10 [1,0,3,0,0,6,8,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step209223 : Forces 13 101 12 [1,9,3,0,0,6,8,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step209224 : Forces 13 101 12 [1,9,3,11,0,6,8,0,4,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step438219 : Forces 13 101 16 [1,9,3,0,11,6,8,0,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438220 : Forces 13 101 16 [1,9,3,15,11,6,8,0,4,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step446460 : Forces 13 101 17 [1,9,3,0,11,6,8,15,4,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446461 : Forces 13 101 17 [1,9,3,16,11,6,8,15,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step446462 : Forces 13 101 17 [1,9,3,0,11,6,8,15,4,16,5,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step438221 : Forces 13 101 16 [1,9,3,0,11,6,8,15,4,0,5,2] [] Required := by
  refine splitGap ?_ step446460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446463 : Forces 13 101 17 [1,9,3,0,11,6,8,0,4,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step446464 : Forces 13 101 17 [1,9,3,16,11,6,8,0,4,15,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step446465 : Forces 13 101 17 [1,9,3,0,11,6,8,16,4,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step438222 : Forces 13 101 16 [1,9,3,0,11,6,8,0,4,15,5,2] [] Required := by
  refine splitGap ?_ step446463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417550 : Forces 13 101 15 [1,9,3,0,11,6,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step438219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438221⟩, True.intro⟩, step438222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376174 : Forces 13 101 14 [1,9,3,0,11,6,8,0,4,0,5,2] [] Required := by
  refine advance 5 7 ?_ step417550
  decide +kernel

theorem step301505 : Forces 13 101 13 [1,9,3,0,11,6,8,0,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376174
  decide +kernel

theorem step209225 : Forces 13 101 12 [1,9,3,0,11,6,8,0,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301505
  decide +kernel

theorem step209226 : Forces 13 101 12 [1,9,3,0,0,6,8,11,4,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e58a41842082102),(714,p 0x5922106),(2143,p 0x294a)] ?_
  decide +kernel

theorem step209227 : Forces 13 101 12 [1,9,3,0,0,6,8,0,4,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x2108162108)] ?_
  decide +kernel

theorem step132903 : Forces 13 101 11 [1,9,3,0,0,6,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step209223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209224⟩, step209225⟩, True.intro⟩, True.intro⟩, step209226⟩, True.intro⟩, step209227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73465 : Forces 13 101 10 [1,9,3,0,0,6,8,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132903
  decide +kernel

theorem step73466 : Forces 13 101 10 [1,0,3,9,0,6,8,0,4,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step132904 : Forces 13 101 11 [1,0,3,0,9,6,8,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132905 : Forces 13 101 11 [1,10,3,0,9,6,8,0,4,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step132906 : Forces 13 101 11 [1,0,3,10,9,6,8,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132907 : Forces 13 101 11 [1,0,3,0,9,6,8,10,4,0,5,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step132908 : Forces 13 101 11 [1,0,3,0,9,6,8,0,4,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step73467 : Forces 13 101 10 [1,0,3,0,9,6,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step132904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132905⟩, True.intro⟩, step132906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132907⟩, True.intro⟩, step132908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73468 : Forces 13 101 10 [1,0,3,0,0,6,8,9,4,0,5,2] [] Required := by
  refine priced 10002 [(385,p 0xc98a48c520528e4cd1883122082),(384,p 0x64c524529044d1883122082),(385,p 0x64c52452903cb1483122082),(769,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73469 : Forces 13 101 10 [1,0,3,0,0,6,8,0,4,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step34347 : Forces 13 101 9 [1,0,3,0,0,6,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step73464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73465⟩, True.intro⟩, step73466⟩, step73467⟩, True.intro⟩, True.intro⟩, step73468⟩, True.intro⟩, step73469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73470 : Forces 13 101 10 [1,0,3,0,0,6,0,8,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step73471 : Forces 13 101 10 [1,9,3,0,0,6,0,8,4,0,5,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step73472 : Forces 13 101 10 [1,0,3,9,0,6,0,8,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step73473 : Forces 13 101 10 [1,0,3,0,9,6,0,8,4,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73474 : Forces 13 101 10 [1,0,3,0,0,6,9,8,4,0,5,2] [] Required := by
  refine priced 10002 [(385,p 0xc98a48c520528e4cd1883122082),(384,p 0x64c524529044d1883122082),(385,p 0x64c52452903cb1483122082),(769,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73475 : Forces 13 101 10 [1,0,3,0,0,6,0,8,4,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step34348 : Forces 13 101 9 [1,0,3,0,0,6,0,8,4,0,5,2] [] Required := by
  refine splitGap ?_ step73470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73471⟩, True.intro⟩, step73472⟩, step73473⟩, True.intro⟩, step73474⟩, True.intro⟩, True.intro⟩, step73475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34349 : Forces 13 101 9 [1,0,3,0,0,6,0,0,4,8,5,2] [] Required := by
  refine priced 9998 [(357,p 0xca649cc3cd1883122082),(714,p 0xaa641cc3cd18830e1882),(1250,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step15323 : Forces 13 101 8 [1,0,3,0,0,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step34343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34344⟩, True.intro⟩, step34345⟩, step34346⟩, True.intro⟩, step34347⟩, step34348⟩, True.intro⟩, step34349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7064 : Forces 13 101 7 [1,0,3,0,0,6,0,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15323
  decide +kernel

theorem step34350 : Forces 13 101 9 [1,0,3,0,0,0,6,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step34351 : Forces 13 101 9 [1,8,3,0,0,0,6,0,4,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58a41842082102),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step34352 : Forces 13 101 9 [1,0,3,8,0,0,6,0,4,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x32629264b41c9a239481ca3162882),(263,p 0x3262924c941c99e314814a3122082),(263,p 0x3262924c941c89e294814a3122082),(790,p 0x325a924c941c89e294814a3122082)] ?_
  decide +kernel

theorem step73476 : Forces 13 101 10 [1,0,3,0,8,0,6,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209228 : Forces 13 101 12 [1,9,3,0,8,0,6,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209229 : Forces 13 101 12 [1,9,3,11,8,0,6,0,4,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step417551 : Forces 13 101 15 [1,9,3,0,8,11,6,0,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417552 : Forces 13 101 15 [1,9,3,14,8,11,6,0,4,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step438223 : Forces 13 101 16 [1,9,3,0,8,11,6,14,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438224 : Forces 13 101 16 [1,9,3,15,8,11,6,14,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438225 : Forces 13 101 16 [1,9,3,0,8,11,6,14,4,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step417553 : Forces 13 101 15 [1,9,3,0,8,11,6,14,4,0,5,2] [] Required := by
  refine splitGap ?_ step438223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417554 : Forces 13 101 15 [1,9,3,0,8,11,6,0,4,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step376175 : Forces 13 101 14 [1,9,3,0,8,11,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step417551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417553⟩, True.intro⟩, step417554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301506 : Forces 13 101 13 [1,9,3,0,8,11,6,0,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376175
  decide +kernel

theorem step209230 : Forces 13 101 12 [1,9,3,0,8,11,6,0,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301506
  decide +kernel

theorem step417555 : Forces 13 101 15 [1,9,3,0,8,0,6,11,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417556 : Forces 13 101 15 [1,9,3,14,8,0,6,11,4,0,5,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step446466 : Forces 13 101 17 [1,9,3,0,8,14,6,11,4,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446467 : Forces 13 101 17 [1,9,3,16,8,14,6,11,4,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step446468 : Forces 13 101 17 [1,9,3,0,8,14,6,11,4,16,5,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step438226 : Forces 13 101 16 [1,9,3,0,8,14,6,11,4,0,5,2] [] Required := by
  refine splitGap ?_ step446466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417557 : Forces 13 101 15 [1,9,3,0,8,14,6,11,4,0,5,2] [] Required := by
  refine advance 7 9 ?_ step438226
  decide +kernel

theorem step417558 : Forces 13 101 15 [1,9,3,0,8,0,6,11,4,14,5,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step376176 : Forces 13 101 14 [1,9,3,0,8,0,6,11,4,0,5,2] [] Required := by
  refine splitGap ?_ step417555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417556⟩, True.intro⟩, step417557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301507 : Forces 13 101 13 [1,9,3,0,8,0,6,11,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376176
  decide +kernel

theorem step209231 : Forces 13 101 12 [1,9,3,0,8,0,6,11,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301507
  decide +kernel

theorem step209232 : Forces 13 101 12 [1,9,3,0,8,0,6,0,4,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step132909 : Forces 13 101 11 [1,9,3,0,8,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step209228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209229⟩, True.intro⟩, step209230⟩, True.intro⟩, step209231⟩, True.intro⟩, step209232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73477 : Forces 13 101 10 [1,9,3,0,8,0,6,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132909
  decide +kernel

theorem step73478 : Forces 13 101 10 [1,0,3,9,8,0,6,0,4,0,5,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step132910 : Forces 13 101 11 [1,0,3,0,8,9,6,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step301508 : Forces 13 101 13 [1,10,3,0,8,9,6,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301509 : Forces 13 101 13 [1,10,3,12,8,9,6,0,4,0,5,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step450926 : Forces 13 101 20 [1,10,3,0,8,9,6,12,4,0,5,2] [19] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450927 : Forces 13 101 20 [1,10,3,19,8,9,6,12,4,0,5,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step450928 : Forces 13 101 20 [1,10,3,0,8,9,6,12,4,19,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step450653 : Forces 13 101 19 [1,10,3,0,8,9,6,12,4,0,5,2] [] Required := by
  refine splitGap ?_ step450926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449827 : Forces 13 101 18 [1,10,3,0,8,9,6,12,4,0,5,2] [] Required := by
  refine advance 6 8 ?_ step450653
  decide +kernel

theorem step446469 : Forces 13 101 17 [1,10,3,0,8,9,6,12,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step449827
  decide +kernel

theorem step438227 : Forces 13 101 16 [1,10,3,0,8,9,6,12,4,0,5,2] [] Required := by
  refine advance 7 9 ?_ step446469
  decide +kernel

theorem step417559 : Forces 13 101 15 [1,10,3,0,8,9,6,12,4,0,5,2] [] Required := by
  refine advance 5 7 ?_ step438227
  decide +kernel

theorem step376177 : Forces 13 101 14 [1,10,3,0,8,9,6,12,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417559
  decide +kernel

theorem step301510 : Forces 13 101 13 [1,10,3,0,8,9,6,12,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step376177
  decide +kernel

theorem step301511 : Forces 13 101 13 [1,10,3,0,8,9,6,0,4,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step209233 : Forces 13 101 12 [1,10,3,0,8,9,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step301508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301510⟩, True.intro⟩, step301511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132911 : Forces 13 101 11 [1,10,3,0,8,9,6,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step209233
  decide +kernel

theorem step132912 : Forces 13 101 11 [1,0,3,10,8,9,6,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132913 : Forces 13 101 11 [1,0,3,0,8,9,6,10,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38d1883162882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step132914 : Forces 13 101 11 [1,0,3,0,8,9,6,0,4,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step73479 : Forces 13 101 10 [1,0,3,0,8,9,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step132910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132911⟩, True.intro⟩, step132912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132913⟩, True.intro⟩, step132914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73480 : Forces 13 101 10 [1,0,3,0,8,0,6,9,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step73481 : Forces 13 101 10 [1,0,3,0,8,0,6,0,4,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34353 : Forces 13 101 9 [1,0,3,0,8,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step73476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73477⟩, True.intro⟩, step73478⟩, True.intro⟩, step73479⟩, True.intro⟩, step73480⟩, True.intro⟩, step73481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73482 : Forces 13 101 10 [1,0,3,0,0,8,6,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step209234 : Forces 13 101 12 [1,9,3,0,0,8,6,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step209235 : Forces 13 101 12 [1,9,3,11,0,8,6,0,4,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step438228 : Forces 13 101 16 [1,9,3,0,11,8,6,0,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step446470 : Forces 13 101 17 [1,9,3,15,11,8,6,0,4,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step446471 : Forces 13 101 17 [1,9,3,15,11,8,6,16,4,0,5,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step446472 : Forces 13 101 17 [1,9,3,15,11,8,6,0,4,16,5,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step438229 : Forces 13 101 16 [1,9,3,15,11,8,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step446470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446471⟩, True.intro⟩, step446472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438230 : Forces 13 101 16 [1,9,3,0,11,8,6,15,4,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step438231 : Forces 13 101 16 [1,9,3,0,11,8,6,0,4,15,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step417560 : Forces 13 101 15 [1,9,3,0,11,8,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step438228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438230⟩, True.intro⟩, step438231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376178 : Forces 13 101 14 [1,9,3,0,11,8,6,0,4,0,5,2] [] Required := by
  refine advance 5 7 ?_ step417560
  decide +kernel

theorem step301512 : Forces 13 101 13 [1,9,3,0,11,8,6,0,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376178
  decide +kernel

theorem step209236 : Forces 13 101 12 [1,9,3,0,11,8,6,0,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301512
  decide +kernel

theorem step209237 : Forces 13 101 12 [1,9,3,0,0,8,6,11,4,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e58a41842082102),(714,p 0x5922106),(2143,p 0x294a)] ?_
  decide +kernel

theorem step209238 : Forces 13 101 12 [1,9,3,0,0,8,6,0,4,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x2108162108)] ?_
  decide +kernel

theorem step132915 : Forces 13 101 11 [1,9,3,0,0,8,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step209234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209235⟩, step209236⟩, True.intro⟩, True.intro⟩, step209237⟩, True.intro⟩, step209238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73483 : Forces 13 101 10 [1,9,3,0,0,8,6,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132915
  decide +kernel

theorem step73484 : Forces 13 101 10 [1,0,3,9,0,8,6,0,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e314818a3122082)] ?_
  decide +kernel

theorem step132916 : Forces 13 101 11 [1,0,3,0,9,8,6,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132917 : Forces 13 101 11 [1,10,3,0,9,8,6,0,4,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step132918 : Forces 13 101 11 [1,0,3,10,9,8,6,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132919 : Forces 13 101 11 [1,0,3,0,9,8,6,10,4,0,5,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step132920 : Forces 13 101 11 [1,0,3,0,9,8,6,0,4,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step73485 : Forces 13 101 10 [1,0,3,0,9,8,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step132916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132917⟩, True.intro⟩, step132918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132919⟩, True.intro⟩, step132920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73486 : Forces 13 101 10 [1,0,3,0,0,8,6,9,4,0,5,2] [] Required := by
  refine priced 10002 [(385,p 0xc98a48c520528e4cd1883122082),(384,p 0x64c524529044d1883122082),(385,p 0x64c52452903cb1483122082),(769,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73487 : Forces 13 101 10 [1,0,3,0,0,8,6,0,4,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step34354 : Forces 13 101 9 [1,0,3,0,0,8,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step73482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73483⟩, True.intro⟩, step73484⟩, step73485⟩, True.intro⟩, True.intro⟩, step73486⟩, True.intro⟩, step73487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34355 : Forces 13 101 9 [1,0,3,0,0,0,6,8,4,0,5,2] [] Required := by
  refine priced 10002 [(658,p 0x326292314818a3934cf1883162882),(263,p 0x19314916a4133cb1483122082),(395,p 0xf2c910830e1882),(395,p 0x34b10840e1882)] ?_
  decide +kernel

theorem step34356 : Forces 13 101 9 [1,0,3,0,0,0,6,0,4,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step15324 : Forces 13 101 8 [1,0,3,0,0,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step34350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34351⟩, True.intro⟩, step34352⟩, step34353⟩, step34354⟩, True.intro⟩, step34355⟩, True.intro⟩, step34356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7065 : Forces 13 101 7 [1,0,3,0,0,0,6,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15324
  decide +kernel

theorem step7066 : Forces 13 101 7 [1,0,3,0,0,0,0,6,4,0,5,2] [] Required := by
  refine priced 10000 [(748,p 0x64c524629055344d1883162882),(233,p 0x64c52462904d344d1883122082),(47,p 0x64c52462904d344b1483122082),(187,p 0x44f2c910830e1882),(187,p 0x3cd14a50e1882),(280,p 0xf18c60e1082)] ?_
  decide +kernel

theorem step7067 : Forces 13 101 7 [1,0,3,0,0,0,0,0,4,6,5,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step2842 : Forces 13 101 6 [1,0,3,0,0,0,0,0,0,4,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d344f1483162882),(1,p 0x3262d46534d13cd1083122082),(1,p 0xc98b5134d13cd14840e1882)] ?_
  decide +kernel

theorem step2843 : Forces 13 101 6 [1,5,3,0,0,0,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a32aaa8a268c41852082902),(1429,p 0x64c5a8aa689e6922106)] ?_
  decide +kernel

theorem step2844 : Forces 13 101 6 [1,0,3,5,0,0,0,0,0,4,0,2] [] Required := by
  refine priced 10002 [(168,p 0x19316a32caeaa2414820a31a3082),(207,p 0x19316a32baa89e314818a3162882),(142,p 0x19316a32aa689e314818a3122082),(265,p 0x19316a32aa289e314818a3122082),(142,p 0x19316a32aa289e314814a3122082),(206,p 0x19316a32aa289a294814a3122082),(214,p 0x19316a2aaa2896294814a3122082),(142,p 0xc98b5154d144b14a4122082),(271,p 0x64c5a889e318c)] ?_
  decide +kernel

end Pure13L101
