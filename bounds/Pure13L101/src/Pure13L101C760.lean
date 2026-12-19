import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66736 : Forces 13 101 10 [1,6,0,0,0,8,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step122180 : Forces 13 101 11 [1,6,9,0,0,8,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step195208 : Forces 13 101 12 [1,6,9,10,0,8,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step195209 : Forces 13 101 12 [1,6,9,10,11,8,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step195210 : Forces 13 101 12 [1,6,9,10,0,8,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step195211 : Forces 13 101 12 [1,6,9,10,0,8,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195212 : Forces 13 101 12 [1,6,9,10,0,8,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122181 : Forces 13 101 11 [1,6,9,10,0,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195209⟩, True.intro⟩, step195210⟩, step195211⟩, True.intro⟩, step195212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195213 : Forces 13 101 12 [1,6,9,0,10,8,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step284145 : Forces 13 101 13 [1,6,9,11,10,8,0,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step284146 : Forces 13 101 13 [1,6,9,11,10,8,12,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step284147 : Forces 13 101 13 [1,6,9,11,10,8,0,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284148 : Forces 13 101 13 [1,6,9,11,10,8,0,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step195214 : Forces 13 101 12 [1,6,9,11,10,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284146⟩, step284147⟩, True.intro⟩, step284148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284149 : Forces 13 101 13 [1,6,9,0,10,8,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step366187 : Forces 13 101 14 [1,6,9,12,10,8,11,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366188 : Forces 13 101 14 [1,6,9,12,10,8,11,13,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step366189 : Forces 13 101 14 [1,6,9,12,10,8,11,0,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284150 : Forces 13 101 13 [1,6,9,12,10,8,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366188⟩, True.intro⟩, step366189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284151 : Forces 13 101 13 [1,6,9,0,10,8,11,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284152 : Forces 13 101 13 [1,6,9,0,10,8,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step195215 : Forces 13 101 12 [1,6,9,0,10,8,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284151⟩, True.intro⟩, step284152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195216 : Forces 13 101 12 [1,6,9,0,10,8,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195217 : Forces 13 101 12 [1,6,9,0,10,8,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122182 : Forces 13 101 11 [1,6,9,0,10,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195214⟩, True.intro⟩, True.intro⟩, step195215⟩, step195216⟩, True.intro⟩, step195217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195218 : Forces 13 101 12 [1,6,9,0,0,8,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step284153 : Forces 13 101 13 [1,6,9,11,0,8,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step284154 : Forces 13 101 13 [1,6,9,11,12,8,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step284155 : Forces 13 101 13 [1,6,9,11,0,8,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284156 : Forces 13 101 13 [1,6,9,11,0,8,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step195219 : Forces 13 101 12 [1,6,9,11,0,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284154⟩, True.intro⟩, True.intro⟩, step284155⟩, True.intro⟩, step284156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284157 : Forces 13 101 13 [1,6,9,0,11,8,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step366190 : Forces 13 101 14 [1,6,9,12,11,8,10,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366191 : Forces 13 101 14 [1,6,9,12,11,8,10,13,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step366192 : Forces 13 101 14 [1,6,9,12,11,8,10,0,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284158 : Forces 13 101 13 [1,6,9,12,11,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366191⟩, True.intro⟩, step366192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284159 : Forces 13 101 13 [1,6,9,0,11,8,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284160 : Forces 13 101 13 [1,6,9,0,11,8,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step195220 : Forces 13 101 12 [1,6,9,0,11,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284159⟩, True.intro⟩, step284160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195221 : Forces 13 101 12 [1,6,9,0,0,8,10,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195222 : Forces 13 101 12 [1,6,9,0,0,8,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122183 : Forces 13 101 11 [1,6,9,0,0,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195219⟩, step195220⟩, True.intro⟩, True.intro⟩, step195221⟩, True.intro⟩, step195222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195223 : Forces 13 101 12 [1,6,9,0,0,8,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step284161 : Forces 13 101 13 [1,6,9,11,0,8,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step284162 : Forces 13 101 13 [1,6,9,11,12,8,0,10,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step284163 : Forces 13 101 13 [1,6,9,11,0,8,12,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step284164 : Forces 13 101 13 [1,6,9,11,0,8,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195224 : Forces 13 101 12 [1,6,9,11,0,8,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284162⟩, True.intro⟩, step284163⟩, True.intro⟩, True.intro⟩, step284164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284165 : Forces 13 101 13 [1,6,9,0,11,8,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step366193 : Forces 13 101 14 [1,6,9,12,11,8,0,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step366194 : Forces 13 101 14 [1,6,9,12,11,8,13,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step366195 : Forces 13 101 14 [1,6,9,12,11,8,0,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284166 : Forces 13 101 13 [1,6,9,12,11,8,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366194⟩, True.intro⟩, True.intro⟩, step366195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366196 : Forces 13 101 14 [1,6,9,0,11,8,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366197 : Forces 13 101 14 [1,6,9,13,11,8,12,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step366198 : Forces 13 101 14 [1,6,9,0,11,8,12,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284167 : Forces 13 101 13 [1,6,9,0,11,8,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284168 : Forces 13 101 13 [1,6,9,0,11,8,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195225 : Forces 13 101 12 [1,6,9,0,11,8,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284166⟩, True.intro⟩, True.intro⟩, step284167⟩, True.intro⟩, True.intro⟩, step284168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284169 : Forces 13 101 13 [1,6,9,0,0,8,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step284170 : Forces 13 101 13 [1,6,9,12,0,8,11,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step366199 : Forces 13 101 14 [1,6,9,0,12,8,11,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366200 : Forces 13 101 14 [1,6,9,13,12,8,11,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step366201 : Forces 13 101 14 [1,6,9,0,12,8,11,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284171 : Forces 13 101 13 [1,6,9,0,12,8,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284172 : Forces 13 101 13 [1,6,9,0,0,8,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195226 : Forces 13 101 12 [1,6,9,0,0,8,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284170⟩, step284171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195227 : Forces 13 101 12 [1,6,9,0,0,8,0,10,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122184 : Forces 13 101 11 [1,6,9,0,0,8,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195224⟩, step195225⟩, True.intro⟩, step195226⟩, True.intro⟩, True.intro⟩, step195227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122185 : Forces 13 101 11 [1,6,9,0,0,8,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66737 : Forces 13 101 10 [1,6,9,0,0,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122181⟩, step122182⟩, True.intro⟩, step122183⟩, step122184⟩, True.intro⟩, step122185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122186 : Forces 13 101 11 [1,6,0,9,0,8,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step195228 : Forces 13 101 12 [1,6,10,9,0,8,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step195229 : Forces 13 101 12 [1,6,10,9,11,8,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step195230 : Forces 13 101 12 [1,6,10,9,0,8,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step284173 : Forces 13 101 13 [1,6,10,9,0,8,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step366202 : Forces 13 101 14 [1,6,10,9,12,8,0,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step366203 : Forces 13 101 14 [1,6,10,9,12,8,13,11,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step366204 : Forces 13 101 14 [1,6,10,9,12,8,0,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step284174 : Forces 13 101 13 [1,6,10,9,12,8,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366203⟩, True.intro⟩, True.intro⟩, step366204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366205 : Forces 13 101 14 [1,6,10,9,0,8,12,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412763 : Forces 13 101 15 [1,6,10,9,13,8,12,11,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step412764 : Forces 13 101 15 [1,6,10,9,13,8,12,11,4,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step366206 : Forces 13 101 14 [1,6,10,9,13,8,12,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step412763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366207 : Forces 13 101 14 [1,6,10,9,0,8,12,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step284175 : Forces 13 101 13 [1,6,10,9,0,8,12,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284176 : Forces 13 101 13 [1,6,10,9,0,8,0,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195231 : Forces 13 101 12 [1,6,10,9,0,8,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284174⟩, True.intro⟩, step284175⟩, True.intro⟩, True.intro⟩, step284176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195232 : Forces 13 101 12 [1,6,10,9,0,8,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122187 : Forces 13 101 11 [1,6,10,9,0,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195229⟩, True.intro⟩, step195230⟩, step195231⟩, True.intro⟩, step195232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195233 : Forces 13 101 12 [1,6,0,9,10,8,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195234 : Forces 13 101 12 [1,6,11,9,10,8,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step195235 : Forces 13 101 12 [1,6,0,9,10,8,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step284177 : Forces 13 101 13 [1,6,0,9,10,8,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284178 : Forces 13 101 13 [1,6,12,9,10,8,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step284179 : Forces 13 101 13 [1,6,0,9,10,8,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step284180 : Forces 13 101 13 [1,6,0,9,10,8,0,11,4,12,2,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step195236 : Forces 13 101 12 [1,6,0,9,10,8,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284179⟩, True.intro⟩, True.intro⟩, step284180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195237 : Forces 13 101 12 [1,6,0,9,10,8,0,0,4,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x1544739839ca24318818c2)] ?_
  decide +kernel

theorem step122188 : Forces 13 101 11 [1,6,0,9,10,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195235⟩, step195236⟩, True.intro⟩, step195237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195238 : Forces 13 101 12 [1,6,0,9,0,8,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step195239 : Forces 13 101 12 [1,6,11,9,0,8,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step284181 : Forces 13 101 13 [1,6,0,9,11,8,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284182 : Forces 13 101 13 [1,6,12,9,11,8,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step366208 : Forces 13 101 14 [1,6,0,9,11,8,10,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366209 : Forces 13 101 14 [1,6,13,9,11,8,10,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step366210 : Forces 13 101 14 [1,6,0,9,11,8,10,12,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284183 : Forces 13 101 13 [1,6,0,9,11,8,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284184 : Forces 13 101 13 [1,6,0,9,11,8,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step195240 : Forces 13 101 12 [1,6,0,9,11,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284183⟩, True.intro⟩, step284184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284185 : Forces 13 101 13 [1,6,0,9,0,8,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284186 : Forces 13 101 13 [1,6,12,9,0,8,10,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step284187 : Forces 13 101 13 [1,6,0,9,12,8,10,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step284188 : Forces 13 101 13 [1,6,0,9,0,8,10,11,4,12,2,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step195241 : Forces 13 101 12 [1,6,0,9,0,8,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284186⟩, True.intro⟩, step284187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195242 : Forces 13 101 12 [1,6,0,9,0,8,10,0,4,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e294824318818c2)] ?_
  decide +kernel

theorem step122189 : Forces 13 101 11 [1,6,0,9,0,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195239⟩, True.intro⟩, step195240⟩, True.intro⟩, True.intro⟩, step195241⟩, True.intro⟩, step195242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195243 : Forces 13 101 12 [1,6,0,9,0,8,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step284189 : Forces 13 101 13 [1,6,11,9,0,8,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step284190 : Forces 13 101 13 [1,6,11,9,12,8,0,10,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step284191 : Forces 13 101 13 [1,6,11,9,0,8,12,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step284192 : Forces 13 101 13 [1,6,11,9,0,8,0,10,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195244 : Forces 13 101 12 [1,6,11,9,0,8,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284190⟩, True.intro⟩, step284191⟩, True.intro⟩, True.intro⟩, step284192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284193 : Forces 13 101 13 [1,6,0,9,11,8,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284194 : Forces 13 101 13 [1,6,12,9,11,8,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step284195 : Forces 13 101 13 [1,6,0,9,11,8,12,10,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step284196 : Forces 13 101 13 [1,6,0,9,11,8,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195245 : Forces 13 101 12 [1,6,0,9,11,8,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284195⟩, True.intro⟩, True.intro⟩, step284196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284197 : Forces 13 101 13 [1,6,0,9,0,8,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284198 : Forces 13 101 13 [1,6,12,9,0,8,11,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step284199 : Forces 13 101 13 [1,6,0,9,12,8,11,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step284200 : Forces 13 101 13 [1,6,0,9,0,8,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195246 : Forces 13 101 12 [1,6,0,9,0,8,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284198⟩, True.intro⟩, step284199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195247 : Forces 13 101 12 [1,6,0,9,0,8,0,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122190 : Forces 13 101 11 [1,6,0,9,0,8,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195244⟩, True.intro⟩, step195245⟩, True.intro⟩, step195246⟩, True.intro⟩, True.intro⟩, step195247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122191 : Forces 13 101 11 [1,6,0,9,0,8,0,0,4,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x5d320e61e314824418820c2),(715,p 0x4d120e61e314824318818c2),(714,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step66738 : Forces 13 101 10 [1,6,0,9,0,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122187⟩, True.intro⟩, step122188⟩, True.intro⟩, step122189⟩, step122190⟩, True.intro⟩, step122191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122192 : Forces 13 101 11 [1,6,0,0,9,8,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step122193 : Forces 13 101 11 [1,6,10,0,9,8,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step195248 : Forces 13 101 12 [1,6,0,10,9,8,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195249 : Forces 13 101 12 [1,6,11,10,9,8,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step195250 : Forces 13 101 12 [1,6,0,10,9,8,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step284201 : Forces 13 101 13 [1,6,0,10,9,8,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284202 : Forces 13 101 13 [1,6,12,10,9,8,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step284203 : Forces 13 101 13 [1,6,0,10,9,8,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step284204 : Forces 13 101 13 [1,6,0,10,9,8,0,11,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195251 : Forces 13 101 12 [1,6,0,10,9,8,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284203⟩, True.intro⟩, True.intro⟩, step284204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195252 : Forces 13 101 12 [1,6,0,10,9,8,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step122194 : Forces 13 101 11 [1,6,0,10,9,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195250⟩, step195251⟩, True.intro⟩, step195252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195253 : Forces 13 101 12 [1,6,0,0,9,8,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step195254 : Forces 13 101 12 [1,6,11,0,9,8,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step284205 : Forces 13 101 13 [1,6,0,11,9,8,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284206 : Forces 13 101 13 [1,6,12,11,9,8,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step366211 : Forces 13 101 14 [1,6,0,11,9,8,10,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366212 : Forces 13 101 14 [1,6,13,11,9,8,10,12,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step366213 : Forces 13 101 14 [1,6,0,11,9,8,10,12,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284207 : Forces 13 101 13 [1,6,0,11,9,8,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284208 : Forces 13 101 13 [1,6,0,11,9,8,10,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195255 : Forces 13 101 12 [1,6,0,11,9,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284207⟩, True.intro⟩, step284208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284209 : Forces 13 101 13 [1,6,0,0,9,8,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284210 : Forces 13 101 13 [1,6,12,0,9,8,10,11,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step284211 : Forces 13 101 13 [1,6,0,12,9,8,10,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step284212 : Forces 13 101 13 [1,6,0,0,9,8,10,11,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195256 : Forces 13 101 12 [1,6,0,0,9,8,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284210⟩, step284211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195257 : Forces 13 101 12 [1,6,0,0,9,8,10,0,4,11,2,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step122195 : Forces 13 101 11 [1,6,0,0,9,8,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195254⟩, step195255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195256⟩, True.intro⟩, step195257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195258 : Forces 13 101 12 [1,6,0,0,9,8,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step195259 : Forces 13 101 12 [1,6,11,0,9,8,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step284213 : Forces 13 101 13 [1,6,0,11,9,8,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step366214 : Forces 13 101 14 [1,6,12,11,9,8,0,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step366215 : Forces 13 101 14 [1,6,12,11,9,8,13,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step366216 : Forces 13 101 14 [1,6,12,11,9,8,0,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step284214 : Forces 13 101 13 [1,6,12,11,9,8,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366215⟩, True.intro⟩, True.intro⟩, step366216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284215 : Forces 13 101 13 [1,6,0,11,9,8,12,10,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step284216 : Forces 13 101 13 [1,6,0,11,9,8,0,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195260 : Forces 13 101 12 [1,6,0,11,9,8,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284215⟩, True.intro⟩, True.intro⟩, step284216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284217 : Forces 13 101 13 [1,6,0,0,9,8,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284218 : Forces 13 101 13 [1,6,12,0,9,8,11,10,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step284219 : Forces 13 101 13 [1,6,0,12,9,8,11,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step284220 : Forces 13 101 13 [1,6,0,0,9,8,11,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195261 : Forces 13 101 12 [1,6,0,0,9,8,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284218⟩, step284219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195262 : Forces 13 101 12 [1,6,0,0,9,8,0,10,4,11,2,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step122196 : Forces 13 101 11 [1,6,0,0,9,8,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195259⟩, step195260⟩, True.intro⟩, True.intro⟩, step195261⟩, True.intro⟩, True.intro⟩, step195262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122197 : Forces 13 101 11 [1,6,0,0,9,8,0,0,4,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step66739 : Forces 13 101 10 [1,6,0,0,9,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122193⟩, step122194⟩, True.intro⟩, True.intro⟩, step122195⟩, step122196⟩, True.intro⟩, step122197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122198 : Forces 13 101 11 [1,6,0,0,0,8,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step122199 : Forces 13 101 11 [1,6,10,0,0,8,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step195263 : Forces 13 101 12 [1,6,0,10,0,8,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step195264 : Forces 13 101 12 [1,6,11,10,0,8,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step284221 : Forces 13 101 13 [1,6,0,10,11,8,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284222 : Forces 13 101 13 [1,6,12,10,11,8,9,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step284223 : Forces 13 101 13 [1,6,0,10,11,8,9,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step284224 : Forces 13 101 13 [1,6,0,10,11,8,9,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195265 : Forces 13 101 12 [1,6,0,10,11,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284223⟩, True.intro⟩, step284224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284225 : Forces 13 101 13 [1,6,0,10,0,8,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284226 : Forces 13 101 13 [1,6,12,10,0,8,9,11,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step284227 : Forces 13 101 13 [1,6,0,10,12,8,9,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step284228 : Forces 13 101 13 [1,6,0,10,0,8,9,11,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195266 : Forces 13 101 12 [1,6,0,10,0,8,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284226⟩, True.intro⟩, step284227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195267 : Forces 13 101 12 [1,6,0,10,0,8,9,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step122200 : Forces 13 101 11 [1,6,0,10,0,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195264⟩, True.intro⟩, step195265⟩, True.intro⟩, True.intro⟩, step195266⟩, True.intro⟩, step195267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195268 : Forces 13 101 12 [1,6,0,0,10,8,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step195269 : Forces 13 101 12 [1,6,11,0,10,8,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step284229 : Forces 13 101 13 [1,6,0,11,10,8,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284230 : Forces 13 101 13 [1,6,12,11,10,8,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step284231 : Forces 13 101 13 [1,6,0,11,10,8,9,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step284232 : Forces 13 101 13 [1,6,0,11,10,8,9,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195270 : Forces 13 101 12 [1,6,0,11,10,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284231⟩, True.intro⟩, step284232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284233 : Forces 13 101 13 [1,6,0,0,10,8,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284234 : Forces 13 101 13 [1,6,12,0,10,8,9,11,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step366217 : Forces 13 101 14 [1,6,0,12,10,8,9,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366218 : Forces 13 101 14 [1,6,13,12,10,8,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step366219 : Forces 13 101 14 [1,6,0,12,10,8,9,11,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284235 : Forces 13 101 13 [1,6,0,12,10,8,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284236 : Forces 13 101 13 [1,6,0,0,10,8,9,11,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195271 : Forces 13 101 12 [1,6,0,0,10,8,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284234⟩, step284235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195272 : Forces 13 101 12 [1,6,0,0,10,8,9,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step122201 : Forces 13 101 11 [1,6,0,0,10,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195269⟩, step195270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195271⟩, True.intro⟩, step195272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195273 : Forces 13 101 12 [1,6,0,0,0,8,9,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step195274 : Forces 13 101 12 [1,6,11,0,0,8,9,10,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step284237 : Forces 13 101 13 [1,6,0,11,0,8,9,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284238 : Forces 13 101 13 [1,6,12,11,0,8,9,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step284239 : Forces 13 101 13 [1,6,0,11,12,8,9,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step284240 : Forces 13 101 13 [1,6,0,11,0,8,9,10,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195275 : Forces 13 101 12 [1,6,0,11,0,8,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284238⟩, True.intro⟩, step284239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195276 : Forces 13 101 12 [1,6,0,0,11,8,9,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step195277 : Forces 13 101 12 [1,6,0,0,0,8,9,10,4,11,2,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step122202 : Forces 13 101 11 [1,6,0,0,0,8,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195274⟩, step195275⟩, step195276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122203 : Forces 13 101 11 [1,6,0,0,0,8,9,0,4,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step66740 : Forces 13 101 10 [1,6,0,0,0,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122199⟩, step122200⟩, step122201⟩, True.intro⟩, True.intro⟩, step122202⟩, True.intro⟩, step122203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122204 : Forces 13 101 11 [1,6,0,0,0,8,0,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step195278 : Forces 13 101 12 [1,6,10,0,0,8,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step284241 : Forces 13 101 13 [1,6,10,11,0,8,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412765 : Forces 13 101 15 [1,6,10,11,12,8,0,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412766 : Forces 13 101 15 [1,6,10,11,12,8,14,9,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step412767 : Forces 13 101 15 [1,6,10,11,12,8,0,9,4,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step366220 : Forces 13 101 14 [1,6,10,11,12,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412766⟩, True.intro⟩, True.intro⟩, step412767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284242 : Forces 13 101 13 [1,6,10,11,12,8,0,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366220
  decide +kernel

theorem step284243 : Forces 13 101 13 [1,6,10,11,0,8,12,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step284244 : Forces 13 101 13 [1,6,10,11,0,8,0,9,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195279 : Forces 13 101 12 [1,6,10,11,0,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284242⟩, True.intro⟩, step284243⟩, True.intro⟩, True.intro⟩, step284244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284245 : Forces 13 101 13 [1,6,10,0,11,8,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412768 : Forces 13 101 15 [1,6,10,12,11,8,0,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412769 : Forces 13 101 15 [1,6,10,12,11,8,14,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step412770 : Forces 13 101 15 [1,6,10,12,11,8,0,9,4,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366221 : Forces 13 101 14 [1,6,10,12,11,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412769⟩, True.intro⟩, True.intro⟩, step412770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284246 : Forces 13 101 13 [1,6,10,12,11,8,0,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366221
  decide +kernel

theorem step412771 : Forces 13 101 15 [1,6,10,0,11,8,12,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412772 : Forces 13 101 15 [1,6,10,14,11,8,12,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step412773 : Forces 13 101 15 [1,6,10,0,11,8,12,9,4,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366222 : Forces 13 101 14 [1,6,10,0,11,8,12,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284247 : Forces 13 101 13 [1,6,10,0,11,8,12,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366222
  decide +kernel

theorem step284248 : Forces 13 101 13 [1,6,10,0,11,8,0,9,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195280 : Forces 13 101 12 [1,6,10,0,11,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284246⟩, True.intro⟩, True.intro⟩, step284247⟩, True.intro⟩, True.intro⟩, step284248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284249 : Forces 13 101 13 [1,6,10,0,0,8,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step284250 : Forces 13 101 13 [1,6,10,12,0,8,11,9,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step284251 : Forces 13 101 13 [1,6,10,0,12,8,11,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step284252 : Forces 13 101 13 [1,6,10,0,0,8,11,9,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195281 : Forces 13 101 12 [1,6,10,0,0,8,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284250⟩, step284251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195282 : Forces 13 101 12 [1,6,10,0,0,8,0,9,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122205 : Forces 13 101 11 [1,6,10,0,0,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195279⟩, step195280⟩, True.intro⟩, step195281⟩, True.intro⟩, True.intro⟩, step195282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195283 : Forces 13 101 12 [1,6,0,10,0,8,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step284253 : Forces 13 101 13 [1,6,11,10,0,8,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412774 : Forces 13 101 15 [1,6,11,10,12,8,0,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412775 : Forces 13 101 15 [1,6,11,10,12,8,14,9,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step412776 : Forces 13 101 15 [1,6,11,10,12,8,0,9,4,14,2,3] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step366223 : Forces 13 101 14 [1,6,11,10,12,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412775⟩, True.intro⟩, True.intro⟩, step412776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284254 : Forces 13 101 13 [1,6,11,10,12,8,0,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366223
  decide +kernel

theorem step284255 : Forces 13 101 13 [1,6,11,10,0,8,12,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step284256 : Forces 13 101 13 [1,6,11,10,0,8,0,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195284 : Forces 13 101 12 [1,6,11,10,0,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284254⟩, True.intro⟩, step284255⟩, True.intro⟩, True.intro⟩, step284256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284257 : Forces 13 101 13 [1,6,0,10,11,8,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284258 : Forces 13 101 13 [1,6,12,10,11,8,0,9,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step284259 : Forces 13 101 13 [1,6,0,10,11,8,12,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step284260 : Forces 13 101 13 [1,6,0,10,11,8,0,9,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step195285 : Forces 13 101 12 [1,6,0,10,11,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284259⟩, True.intro⟩, True.intro⟩, step284260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284261 : Forces 13 101 13 [1,6,0,10,0,8,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284262 : Forces 13 101 13 [1,6,12,10,0,8,11,9,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step284263 : Forces 13 101 13 [1,6,0,10,12,8,11,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step284264 : Forces 13 101 13 [1,6,0,10,0,8,11,9,4,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step195286 : Forces 13 101 12 [1,6,0,10,0,8,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284262⟩, True.intro⟩, step284263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195287 : Forces 13 101 12 [1,6,0,10,0,8,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122206 : Forces 13 101 11 [1,6,0,10,0,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195284⟩, True.intro⟩, step195285⟩, True.intro⟩, step195286⟩, True.intro⟩, True.intro⟩, step195287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195288 : Forces 13 101 12 [1,6,0,0,10,8,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step195289 : Forces 13 101 12 [1,6,11,0,10,8,0,9,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step284265 : Forces 13 101 13 [1,6,0,11,10,8,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284266 : Forces 13 101 13 [1,6,12,11,10,8,0,9,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step284267 : Forces 13 101 13 [1,6,0,11,10,8,12,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step284268 : Forces 13 101 13 [1,6,0,11,10,8,0,9,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step195290 : Forces 13 101 12 [1,6,0,11,10,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284267⟩, True.intro⟩, True.intro⟩, step284268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284269 : Forces 13 101 13 [1,6,0,0,10,8,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284270 : Forces 13 101 13 [1,6,12,0,10,8,11,9,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step412777 : Forces 13 101 15 [1,6,0,12,10,8,11,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412778 : Forces 13 101 15 [1,6,14,12,10,8,11,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step412779 : Forces 13 101 15 [1,6,0,12,10,8,11,9,4,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step366224 : Forces 13 101 14 [1,6,0,12,10,8,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284271 : Forces 13 101 13 [1,6,0,12,10,8,11,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366224
  decide +kernel

theorem step284272 : Forces 13 101 13 [1,6,0,0,10,8,11,9,4,12,2,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step195291 : Forces 13 101 12 [1,6,0,0,10,8,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284270⟩, step284271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195292 : Forces 13 101 12 [1,6,0,0,10,8,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122207 : Forces 13 101 11 [1,6,0,0,10,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195289⟩, step195290⟩, True.intro⟩, True.intro⟩, step195291⟩, True.intro⟩, True.intro⟩, step195292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195293 : Forces 13 101 12 [1,6,0,0,0,8,10,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step195294 : Forces 13 101 12 [1,6,11,0,0,8,10,9,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step284273 : Forces 13 101 13 [1,6,0,11,0,8,10,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284274 : Forces 13 101 13 [1,6,12,11,0,8,10,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step284275 : Forces 13 101 13 [1,6,0,11,12,8,10,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step284276 : Forces 13 101 13 [1,6,0,11,0,8,10,9,4,12,2,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step195295 : Forces 13 101 12 [1,6,0,11,0,8,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284274⟩, True.intro⟩, step284275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195296 : Forces 13 101 12 [1,6,0,0,11,8,10,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step195297 : Forces 13 101 12 [1,6,0,0,0,8,10,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122208 : Forces 13 101 11 [1,6,0,0,0,8,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195294⟩, step195295⟩, step195296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122209 : Forces 13 101 11 [1,6,0,0,0,8,0,9,4,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step66741 : Forces 13 101 10 [1,6,0,0,0,8,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122205⟩, step122206⟩, step122207⟩, True.intro⟩, step122208⟩, True.intro⟩, True.intro⟩, step122209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66742 : Forces 13 101 10 [1,6,0,0,0,8,0,0,4,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step31519 : Forces 13 101 9 [1,6,0,0,0,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66737⟩, step66738⟩, step66739⟩, True.intro⟩, step66740⟩, step66741⟩, True.intro⟩, step66742⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
