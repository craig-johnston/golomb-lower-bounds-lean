import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88019 : Forces 13 101 10 [1,6,8,0,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step150186 : Forces 13 101 11 [1,6,8,9,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step150187 : Forces 13 101 11 [1,6,8,9,10,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step150188 : Forces 13 101 11 [1,6,8,9,0,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step229137 : Forces 13 101 12 [1,6,8,9,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229138 : Forces 13 101 12 [1,6,8,9,11,4,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step229139 : Forces 13 101 12 [1,6,8,9,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step322939 : Forces 13 101 13 [1,6,8,9,0,4,0,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step322940 : Forces 13 101 13 [1,6,8,9,12,4,0,10,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step390226 : Forces 13 101 14 [1,6,8,9,0,4,12,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step390227 : Forces 13 101 14 [1,6,8,9,13,4,12,10,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step390228 : Forces 13 101 14 [1,6,8,9,0,4,12,10,11,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step322941 : Forces 13 101 13 [1,6,8,9,0,4,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step390226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322942 : Forces 13 101 13 [1,6,8,9,0,4,0,10,11,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229140 : Forces 13 101 12 [1,6,8,9,0,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step322939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322940⟩, True.intro⟩, step322941⟩, True.intro⟩, True.intro⟩, step322942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229141 : Forces 13 101 12 [1,6,8,9,0,4,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150189 : Forces 13 101 11 [1,6,8,9,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229138⟩, True.intro⟩, step229139⟩, True.intro⟩, step229140⟩, step229141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229142 : Forces 13 101 12 [1,6,8,9,0,4,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229143 : Forces 13 101 12 [1,6,8,9,11,4,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step229144 : Forces 13 101 12 [1,6,8,9,0,4,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step322943 : Forces 13 101 13 [1,6,8,9,0,4,0,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step322944 : Forces 13 101 13 [1,6,8,9,12,4,0,11,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step322945 : Forces 13 101 13 [1,6,8,9,0,4,12,11,10,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step322946 : Forces 13 101 13 [1,6,8,9,0,4,0,11,10,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step229145 : Forces 13 101 12 [1,6,8,9,0,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step322943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322944⟩, True.intro⟩, step322945⟩, True.intro⟩, True.intro⟩, step322946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229146 : Forces 13 101 12 [1,6,8,9,0,4,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150190 : Forces 13 101 11 [1,6,8,9,0,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229143⟩, True.intro⟩, step229144⟩, step229145⟩, True.intro⟩, step229146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150191 : Forces 13 101 11 [1,6,8,9,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88020 : Forces 13 101 10 [1,6,8,9,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150187⟩, True.intro⟩, step150188⟩, step150189⟩, step150190⟩, step150191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150192 : Forces 13 101 11 [1,6,8,0,9,4,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step150193 : Forces 13 101 11 [1,6,8,10,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step150194 : Forces 13 101 11 [1,6,8,0,9,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step229147 : Forces 13 101 12 [1,6,8,0,9,4,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step229148 : Forces 13 101 12 [1,6,8,11,9,4,0,10,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step229149 : Forces 13 101 12 [1,6,8,0,9,4,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step322947 : Forces 13 101 13 [1,6,8,0,9,4,0,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322948 : Forces 13 101 13 [1,6,8,12,9,4,0,10,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step322949 : Forces 13 101 13 [1,6,8,0,9,4,12,10,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step322950 : Forces 13 101 13 [1,6,8,0,9,4,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229150 : Forces 13 101 12 [1,6,8,0,9,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step322947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322948⟩, True.intro⟩, True.intro⟩, step322949⟩, True.intro⟩, True.intro⟩, step322950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229151 : Forces 13 101 12 [1,6,8,0,9,4,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150195 : Forces 13 101 11 [1,6,8,0,9,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229148⟩, True.intro⟩, True.intro⟩, step229149⟩, True.intro⟩, step229150⟩, step229151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229152 : Forces 13 101 12 [1,6,8,0,9,4,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step229153 : Forces 13 101 12 [1,6,8,11,9,4,0,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step229154 : Forces 13 101 12 [1,6,8,0,9,4,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step322951 : Forces 13 101 13 [1,6,8,0,9,4,0,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322952 : Forces 13 101 13 [1,6,8,12,9,4,0,11,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step322953 : Forces 13 101 13 [1,6,8,0,9,4,12,11,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step322954 : Forces 13 101 13 [1,6,8,0,9,4,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229155 : Forces 13 101 12 [1,6,8,0,9,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step322951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322952⟩, True.intro⟩, True.intro⟩, step322953⟩, True.intro⟩, True.intro⟩, step322954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229156 : Forces 13 101 12 [1,6,8,0,9,4,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150196 : Forces 13 101 11 [1,6,8,0,9,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229153⟩, True.intro⟩, True.intro⟩, step229154⟩, step229155⟩, True.intro⟩, step229156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150197 : Forces 13 101 11 [1,6,8,0,9,4,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88021 : Forces 13 101 10 [1,6,8,0,9,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150193⟩, True.intro⟩, True.intro⟩, step150194⟩, step150195⟩, step150196⟩, step150197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150198 : Forces 13 101 11 [1,6,8,0,0,4,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step229157 : Forces 13 101 12 [1,6,8,10,0,4,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step229158 : Forces 13 101 12 [1,6,8,10,11,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step229159 : Forces 13 101 12 [1,6,8,10,0,4,9,11,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step322955 : Forces 13 101 13 [1,6,8,10,0,4,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step322956 : Forces 13 101 13 [1,6,8,10,12,4,9,0,11,0,3,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step322957 : Forces 13 101 13 [1,6,8,10,0,4,9,12,11,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step322958 : Forces 13 101 13 [1,6,8,10,0,4,9,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229160 : Forces 13 101 12 [1,6,8,10,0,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step322955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322956⟩, True.intro⟩, True.intro⟩, step322957⟩, True.intro⟩, step322958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229161 : Forces 13 101 12 [1,6,8,10,0,4,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150199 : Forces 13 101 11 [1,6,8,10,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229158⟩, True.intro⟩, True.intro⟩, step229159⟩, step229160⟩, step229161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150200 : Forces 13 101 11 [1,6,8,0,10,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step229162 : Forces 13 101 12 [1,6,8,0,0,4,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step229163 : Forces 13 101 12 [1,6,8,11,0,4,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step229164 : Forces 13 101 12 [1,6,8,0,11,4,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step322959 : Forces 13 101 13 [1,6,8,0,0,4,9,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step448613 : Forces 13 101 17 [1,6,8,12,0,4,9,10,11,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step448614 : Forces 13 101 17 [1,6,8,12,16,4,9,10,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step448615 : Forces 13 101 17 [1,6,8,12,0,4,9,10,11,16,3,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step442154 : Forces 13 101 16 [1,6,8,12,0,4,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step448613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426049 : Forces 13 101 15 [1,6,8,12,0,4,9,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442154
  decide +kernel

theorem step390229 : Forces 13 101 14 [1,6,8,12,0,4,9,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step426049
  decide +kernel

theorem step322960 : Forces 13 101 13 [1,6,8,12,0,4,9,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390229
  decide +kernel

theorem step322961 : Forces 13 101 13 [1,6,8,0,12,4,9,10,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step322962 : Forces 13 101 13 [1,6,8,0,0,4,9,10,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229165 : Forces 13 101 12 [1,6,8,0,0,4,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step322959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322960⟩, step322961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229166 : Forces 13 101 12 [1,6,8,0,0,4,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150201 : Forces 13 101 11 [1,6,8,0,0,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229163⟩, step229164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229165⟩, step229166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229167 : Forces 13 101 12 [1,6,8,0,0,4,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step322963 : Forces 13 101 13 [1,6,8,11,0,4,9,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step322964 : Forces 13 101 13 [1,6,8,11,12,4,9,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step322965 : Forces 13 101 13 [1,6,8,11,0,4,9,12,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step322966 : Forces 13 101 13 [1,6,8,11,0,4,9,0,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229168 : Forces 13 101 12 [1,6,8,11,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step322963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322964⟩, True.intro⟩, True.intro⟩, step322965⟩, True.intro⟩, step322966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229169 : Forces 13 101 12 [1,6,8,0,11,4,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step322967 : Forces 13 101 13 [1,6,8,0,0,4,9,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step322968 : Forces 13 101 13 [1,6,8,12,0,4,9,11,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step322969 : Forces 13 101 13 [1,6,8,0,12,4,9,11,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step322970 : Forces 13 101 13 [1,6,8,0,0,4,9,11,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229170 : Forces 13 101 12 [1,6,8,0,0,4,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step322967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322968⟩, step322969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229171 : Forces 13 101 12 [1,6,8,0,0,4,9,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150202 : Forces 13 101 11 [1,6,8,0,0,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229168⟩, step229169⟩, True.intro⟩, True.intro⟩, step229170⟩, True.intro⟩, step229171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150203 : Forces 13 101 11 [1,6,8,0,0,4,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88022 : Forces 13 101 10 [1,6,8,0,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150199⟩, step150200⟩, True.intro⟩, True.intro⟩, step150201⟩, step150202⟩, step150203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150204 : Forces 13 101 11 [1,6,8,0,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step229172 : Forces 13 101 12 [1,6,8,10,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229173 : Forces 13 101 12 [1,6,8,10,11,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step229174 : Forces 13 101 12 [1,6,8,10,0,4,11,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step322971 : Forces 13 101 13 [1,6,8,10,0,4,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step390230 : Forces 13 101 14 [1,6,8,10,12,4,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step390231 : Forces 13 101 14 [1,6,8,10,12,4,13,9,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step390232 : Forces 13 101 14 [1,6,8,10,12,4,0,9,11,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step322972 : Forces 13 101 13 [1,6,8,10,12,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step390230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390231⟩, True.intro⟩, True.intro⟩, step390232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322973 : Forces 13 101 13 [1,6,8,10,0,4,12,9,11,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step322974 : Forces 13 101 13 [1,6,8,10,0,4,0,9,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229175 : Forces 13 101 12 [1,6,8,10,0,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step322971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322972⟩, True.intro⟩, step322973⟩, True.intro⟩, True.intro⟩, step322974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229176 : Forces 13 101 12 [1,6,8,10,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150205 : Forces 13 101 11 [1,6,8,10,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229173⟩, True.intro⟩, step229174⟩, True.intro⟩, step229175⟩, step229176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150206 : Forces 13 101 11 [1,6,8,0,10,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step150207 : Forces 13 101 11 [1,6,8,0,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step229177 : Forces 13 101 12 [1,6,8,0,0,4,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step229178 : Forces 13 101 12 [1,6,8,11,0,4,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step229179 : Forces 13 101 12 [1,6,8,0,11,4,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step229180 : Forces 13 101 12 [1,6,8,0,0,4,11,9,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step229181 : Forces 13 101 12 [1,6,8,0,0,4,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150208 : Forces 13 101 11 [1,6,8,0,0,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step229177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229178⟩, step229179⟩, True.intro⟩, step229180⟩, True.intro⟩, True.intro⟩, step229181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150209 : Forces 13 101 11 [1,6,8,0,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88023 : Forces 13 101 10 [1,6,8,0,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step150204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150205⟩, step150206⟩, True.intro⟩, step150207⟩, True.intro⟩, step150208⟩, step150209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150210 : Forces 13 101 11 [1,6,8,0,0,4,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step229182 : Forces 13 101 12 [1,6,8,10,0,4,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229183 : Forces 13 101 12 [1,6,8,10,11,4,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step229184 : Forces 13 101 12 [1,6,8,10,0,4,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step322975 : Forces 13 101 13 [1,6,8,10,0,4,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step390233 : Forces 13 101 14 [1,6,8,10,12,4,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step390234 : Forces 13 101 14 [1,6,8,10,12,4,13,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step390235 : Forces 13 101 14 [1,6,8,10,12,4,0,11,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step322976 : Forces 13 101 13 [1,6,8,10,12,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390234⟩, True.intro⟩, True.intro⟩, step390235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390236 : Forces 13 101 14 [1,6,8,10,0,4,12,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step390237 : Forces 13 101 14 [1,6,8,10,13,4,12,11,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step390238 : Forces 13 101 14 [1,6,8,10,0,4,12,11,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step322977 : Forces 13 101 13 [1,6,8,10,0,4,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322978 : Forces 13 101 13 [1,6,8,10,0,4,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229185 : Forces 13 101 12 [1,6,8,10,0,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step322975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322976⟩, True.intro⟩, step322977⟩, True.intro⟩, True.intro⟩, step322978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229186 : Forces 13 101 12 [1,6,8,10,0,4,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150211 : Forces 13 101 11 [1,6,8,10,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229183⟩, True.intro⟩, step229184⟩, step229185⟩, True.intro⟩, step229186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150212 : Forces 13 101 11 [1,6,8,0,10,4,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step150213 : Forces 13 101 11 [1,6,8,0,0,4,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step229187 : Forces 13 101 12 [1,6,8,0,0,4,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step229188 : Forces 13 101 12 [1,6,8,11,0,4,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step229189 : Forces 13 101 12 [1,6,8,0,11,4,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step229190 : Forces 13 101 12 [1,6,8,0,0,4,11,10,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step229191 : Forces 13 101 12 [1,6,8,0,0,4,0,10,9,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150214 : Forces 13 101 11 [1,6,8,0,0,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step229187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229188⟩, step229189⟩, True.intro⟩, step229190⟩, True.intro⟩, True.intro⟩, step229191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150215 : Forces 13 101 11 [1,6,8,0,0,4,0,0,9,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88024 : Forces 13 101 10 [1,6,8,0,0,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step150210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150211⟩, step150212⟩, True.intro⟩, step150213⟩, step150214⟩, True.intro⟩, step150215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88025 : Forces 13 101 10 [1,6,8,0,0,4,0,0,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step42534 : Forces 13 101 9 [1,6,8,0,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88020⟩, step88021⟩, True.intro⟩, step88022⟩, step88023⟩, step88024⟩, step88025⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
