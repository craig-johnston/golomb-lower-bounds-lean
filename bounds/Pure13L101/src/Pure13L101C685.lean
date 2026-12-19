import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65335 : Forces 13 101 10 [1,6,8,0,0,4,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step120142 : Forces 13 101 11 [1,6,8,9,0,4,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step120143 : Forces 13 101 11 [1,6,8,9,10,4,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step120144 : Forces 13 101 11 [1,6,8,9,0,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step191196 : Forces 13 101 12 [1,6,8,9,0,4,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191197 : Forces 13 101 12 [1,6,8,9,11,4,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step191198 : Forces 13 101 12 [1,6,8,9,0,4,11,10,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step279184 : Forces 13 101 13 [1,6,8,9,0,4,0,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279185 : Forces 13 101 13 [1,6,8,9,12,4,0,10,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step363143 : Forces 13 101 14 [1,6,8,9,0,4,12,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step363144 : Forces 13 101 14 [1,6,8,9,13,4,12,10,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step363145 : Forces 13 101 14 [1,6,8,9,0,4,12,10,11,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step279186 : Forces 13 101 13 [1,6,8,9,0,4,12,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step363143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279187 : Forces 13 101 13 [1,6,8,9,0,4,0,10,11,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191199 : Forces 13 101 12 [1,6,8,9,0,4,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step279184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279185⟩, True.intro⟩, step279186⟩, True.intro⟩, True.intro⟩, step279187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191200 : Forces 13 101 12 [1,6,8,9,0,4,0,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step120145 : Forces 13 101 11 [1,6,8,9,0,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191197⟩, True.intro⟩, step191198⟩, True.intro⟩, step191199⟩, step191200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191201 : Forces 13 101 12 [1,6,8,9,0,4,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191202 : Forces 13 101 12 [1,6,8,9,11,4,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step191203 : Forces 13 101 12 [1,6,8,9,0,4,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step279188 : Forces 13 101 13 [1,6,8,9,0,4,0,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279189 : Forces 13 101 13 [1,6,8,9,12,4,0,11,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step279190 : Forces 13 101 13 [1,6,8,9,0,4,12,11,10,0,2,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step279191 : Forces 13 101 13 [1,6,8,9,0,4,0,11,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191204 : Forces 13 101 12 [1,6,8,9,0,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step279188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279189⟩, True.intro⟩, step279190⟩, True.intro⟩, True.intro⟩, step279191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191205 : Forces 13 101 12 [1,6,8,9,0,4,0,0,10,11,2,3] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step120146 : Forces 13 101 11 [1,6,8,9,0,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191202⟩, True.intro⟩, step191203⟩, step191204⟩, True.intro⟩, step191205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120147 : Forces 13 101 11 [1,6,8,9,0,4,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65336 : Forces 13 101 10 [1,6,8,9,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120143⟩, True.intro⟩, step120144⟩, step120145⟩, step120146⟩, step120147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120148 : Forces 13 101 11 [1,6,8,0,9,4,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step120149 : Forces 13 101 11 [1,6,8,10,9,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step120150 : Forces 13 101 11 [1,6,8,0,9,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step191206 : Forces 13 101 12 [1,6,8,0,9,4,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step191207 : Forces 13 101 12 [1,6,8,11,9,4,0,10,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step191208 : Forces 13 101 12 [1,6,8,0,9,4,11,10,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step279192 : Forces 13 101 13 [1,6,8,0,9,4,0,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279193 : Forces 13 101 13 [1,6,8,12,9,4,0,10,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step279194 : Forces 13 101 13 [1,6,8,0,9,4,12,10,11,0,2,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step279195 : Forces 13 101 13 [1,6,8,0,9,4,0,10,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191209 : Forces 13 101 12 [1,6,8,0,9,4,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step279192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279193⟩, True.intro⟩, True.intro⟩, step279194⟩, True.intro⟩, True.intro⟩, step279195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191210 : Forces 13 101 12 [1,6,8,0,9,4,0,10,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120151 : Forces 13 101 11 [1,6,8,0,9,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191207⟩, True.intro⟩, True.intro⟩, step191208⟩, True.intro⟩, step191209⟩, step191210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191211 : Forces 13 101 12 [1,6,8,0,9,4,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step191212 : Forces 13 101 12 [1,6,8,11,9,4,0,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step191213 : Forces 13 101 12 [1,6,8,0,9,4,11,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step279196 : Forces 13 101 13 [1,6,8,0,9,4,0,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279197 : Forces 13 101 13 [1,6,8,12,9,4,0,11,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step279198 : Forces 13 101 13 [1,6,8,0,9,4,12,11,10,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step279199 : Forces 13 101 13 [1,6,8,0,9,4,0,11,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191214 : Forces 13 101 12 [1,6,8,0,9,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step279196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279197⟩, True.intro⟩, True.intro⟩, step279198⟩, True.intro⟩, True.intro⟩, step279199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191215 : Forces 13 101 12 [1,6,8,0,9,4,0,0,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120152 : Forces 13 101 11 [1,6,8,0,9,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191212⟩, True.intro⟩, True.intro⟩, step191213⟩, step191214⟩, True.intro⟩, step191215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120153 : Forces 13 101 11 [1,6,8,0,9,4,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65337 : Forces 13 101 10 [1,6,8,0,9,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120149⟩, True.intro⟩, True.intro⟩, step120150⟩, step120151⟩, step120152⟩, step120153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120154 : Forces 13 101 11 [1,6,8,0,0,4,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step191216 : Forces 13 101 12 [1,6,8,10,0,4,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step191217 : Forces 13 101 12 [1,6,8,10,11,4,9,0,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step191218 : Forces 13 101 12 [1,6,8,10,0,4,9,11,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step279200 : Forces 13 101 13 [1,6,8,10,0,4,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279201 : Forces 13 101 13 [1,6,8,10,12,4,9,0,11,0,2,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step279202 : Forces 13 101 13 [1,6,8,10,0,4,9,12,11,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step279203 : Forces 13 101 13 [1,6,8,10,0,4,9,0,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191219 : Forces 13 101 12 [1,6,8,10,0,4,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step279200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279201⟩, True.intro⟩, True.intro⟩, step279202⟩, True.intro⟩, step279203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191220 : Forces 13 101 12 [1,6,8,10,0,4,9,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120155 : Forces 13 101 11 [1,6,8,10,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191217⟩, True.intro⟩, True.intro⟩, step191218⟩, step191219⟩, step191220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120156 : Forces 13 101 11 [1,6,8,0,10,4,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step191221 : Forces 13 101 12 [1,6,8,0,0,4,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step191222 : Forces 13 101 12 [1,6,8,11,0,4,9,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step191223 : Forces 13 101 12 [1,6,8,0,11,4,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step279204 : Forces 13 101 13 [1,6,8,0,0,4,9,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step445642 : Forces 13 101 17 [1,6,8,12,0,4,9,10,11,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step445643 : Forces 13 101 17 [1,6,8,12,16,4,9,10,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step445644 : Forces 13 101 17 [1,6,8,12,0,4,9,10,11,16,2,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step435409 : Forces 13 101 16 [1,6,8,12,0,4,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step445642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411177 : Forces 13 101 15 [1,6,8,12,0,4,9,10,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435409
  decide +kernel

theorem step363146 : Forces 13 101 14 [1,6,8,12,0,4,9,10,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step411177
  decide +kernel

theorem step279205 : Forces 13 101 13 [1,6,8,12,0,4,9,10,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363146
  decide +kernel

theorem step279206 : Forces 13 101 13 [1,6,8,0,12,4,9,10,11,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step279207 : Forces 13 101 13 [1,6,8,0,0,4,9,10,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191224 : Forces 13 101 12 [1,6,8,0,0,4,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step279204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279205⟩, step279206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191225 : Forces 13 101 12 [1,6,8,0,0,4,9,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120157 : Forces 13 101 11 [1,6,8,0,0,4,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191222⟩, step191223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191224⟩, step191225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191226 : Forces 13 101 12 [1,6,8,0,0,4,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step279208 : Forces 13 101 13 [1,6,8,11,0,4,9,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279209 : Forces 13 101 13 [1,6,8,11,12,4,9,0,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step279210 : Forces 13 101 13 [1,6,8,11,0,4,9,12,10,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step279211 : Forces 13 101 13 [1,6,8,11,0,4,9,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191227 : Forces 13 101 12 [1,6,8,11,0,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step279208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279209⟩, True.intro⟩, True.intro⟩, step279210⟩, True.intro⟩, step279211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191228 : Forces 13 101 12 [1,6,8,0,11,4,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step279212 : Forces 13 101 13 [1,6,8,0,0,4,9,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step279213 : Forces 13 101 13 [1,6,8,12,0,4,9,11,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step279214 : Forces 13 101 13 [1,6,8,0,12,4,9,11,10,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step279215 : Forces 13 101 13 [1,6,8,0,0,4,9,11,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191229 : Forces 13 101 12 [1,6,8,0,0,4,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step279212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279213⟩, step279214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191230 : Forces 13 101 12 [1,6,8,0,0,4,9,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120158 : Forces 13 101 11 [1,6,8,0,0,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191227⟩, step191228⟩, True.intro⟩, True.intro⟩, step191229⟩, True.intro⟩, step191230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120159 : Forces 13 101 11 [1,6,8,0,0,4,9,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65338 : Forces 13 101 10 [1,6,8,0,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120155⟩, step120156⟩, True.intro⟩, True.intro⟩, step120157⟩, step120158⟩, step120159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120160 : Forces 13 101 11 [1,6,8,0,0,4,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step191231 : Forces 13 101 12 [1,6,8,10,0,4,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191232 : Forces 13 101 12 [1,6,8,10,11,4,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step191233 : Forces 13 101 12 [1,6,8,10,0,4,11,9,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step279216 : Forces 13 101 13 [1,6,8,10,0,4,0,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279217 : Forces 13 101 13 [1,6,8,10,12,4,0,9,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step279218 : Forces 13 101 13 [1,6,8,10,0,4,12,9,11,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step279219 : Forces 13 101 13 [1,6,8,10,0,4,0,9,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191234 : Forces 13 101 12 [1,6,8,10,0,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step279216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279217⟩, True.intro⟩, step279218⟩, True.intro⟩, True.intro⟩, step279219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191235 : Forces 13 101 12 [1,6,8,10,0,4,0,9,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step120161 : Forces 13 101 11 [1,6,8,10,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191232⟩, True.intro⟩, step191233⟩, True.intro⟩, step191234⟩, step191235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120162 : Forces 13 101 11 [1,6,8,0,10,4,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step120163 : Forces 13 101 11 [1,6,8,0,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step191236 : Forces 13 101 12 [1,6,8,0,0,4,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step191237 : Forces 13 101 12 [1,6,8,11,0,4,0,9,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step191238 : Forces 13 101 12 [1,6,8,0,11,4,0,9,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step191239 : Forces 13 101 12 [1,6,8,0,0,4,11,9,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step191240 : Forces 13 101 12 [1,6,8,0,0,4,0,9,10,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x4473986922106),(1,p 0x739c6922106)] ?_
  decide +kernel

theorem step120164 : Forces 13 101 11 [1,6,8,0,0,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step191236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191237⟩, step191238⟩, True.intro⟩, step191239⟩, True.intro⟩, True.intro⟩, step191240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120165 : Forces 13 101 11 [1,6,8,0,0,4,0,9,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65339 : Forces 13 101 10 [1,6,8,0,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120161⟩, step120162⟩, True.intro⟩, step120163⟩, True.intro⟩, step120164⟩, step120165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120166 : Forces 13 101 11 [1,6,8,0,0,4,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step191241 : Forces 13 101 12 [1,6,8,10,0,4,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191242 : Forces 13 101 12 [1,6,8,10,11,4,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step191243 : Forces 13 101 12 [1,6,8,10,0,4,11,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step279220 : Forces 13 101 13 [1,6,8,10,0,4,0,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279221 : Forces 13 101 13 [1,6,8,10,12,4,0,11,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step363147 : Forces 13 101 14 [1,6,8,10,0,4,12,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step363148 : Forces 13 101 14 [1,6,8,10,13,4,12,11,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step363149 : Forces 13 101 14 [1,6,8,10,0,4,12,11,9,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step279222 : Forces 13 101 13 [1,6,8,10,0,4,12,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279223 : Forces 13 101 13 [1,6,8,10,0,4,0,11,9,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191244 : Forces 13 101 12 [1,6,8,10,0,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step279220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279221⟩, True.intro⟩, step279222⟩, True.intro⟩, True.intro⟩, step279223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191245 : Forces 13 101 12 [1,6,8,10,0,4,0,0,9,11,2,3] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step120167 : Forces 13 101 11 [1,6,8,10,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191242⟩, True.intro⟩, step191243⟩, step191244⟩, True.intro⟩, step191245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120168 : Forces 13 101 11 [1,6,8,0,10,4,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step120169 : Forces 13 101 11 [1,6,8,0,0,4,10,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step191246 : Forces 13 101 12 [1,6,8,0,0,4,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step191247 : Forces 13 101 12 [1,6,8,11,0,4,0,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step191248 : Forces 13 101 12 [1,6,8,0,11,4,0,10,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step191249 : Forces 13 101 12 [1,6,8,0,0,4,11,10,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step191250 : Forces 13 101 12 [1,6,8,0,0,4,0,10,9,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x4473986922106),(1,p 0x739c6922106)] ?_
  decide +kernel

theorem step120170 : Forces 13 101 11 [1,6,8,0,0,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step191246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191247⟩, step191248⟩, True.intro⟩, step191249⟩, True.intro⟩, True.intro⟩, step191250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120171 : Forces 13 101 11 [1,6,8,0,0,4,0,0,9,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65340 : Forces 13 101 10 [1,6,8,0,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120167⟩, step120168⟩, True.intro⟩, step120169⟩, step120170⟩, True.intro⟩, step120171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65341 : Forces 13 101 10 [1,6,8,0,0,4,0,0,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step30868 : Forces 13 101 9 [1,6,8,0,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65336⟩, step65337⟩, True.intro⟩, step65338⟩, step65339⟩, step65340⟩, step65341⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
