import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26617 : Forces 13 101 9 [1,4,0,0,0,2,0,7,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110317 : Forces 13 101 11 [1,4,8,0,0,2,0,7,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step110318 : Forces 13 101 11 [1,4,8,10,0,2,0,7,0,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step110319 : Forces 13 101 11 [1,4,8,0,10,2,0,7,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step110320 : Forces 13 101 11 [1,4,8,0,0,2,10,7,0,0,6,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step177233 : Forces 13 101 12 [1,4,8,0,0,2,0,7,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step406883 : Forces 13 101 15 [1,4,8,11,0,2,0,7,10,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step406884 : Forces 13 101 15 [1,4,8,11,14,2,0,7,10,0,6,3] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step406885 : Forces 13 101 15 [1,4,8,11,0,2,14,7,10,0,6,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step406886 : Forces 13 101 15 [1,4,8,11,0,2,0,7,10,14,6,3] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step355061 : Forces 13 101 14 [1,4,8,11,0,2,0,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step406883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406884⟩, True.intro⟩, step406885⟩, True.intro⟩, True.intro⟩, step406886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265157 : Forces 13 101 13 [1,4,8,11,0,2,0,7,10,0,6,3] [] Required := by
  refine advance 0 3 ?_ step355061
  decide +kernel

theorem step177234 : Forces 13 101 12 [1,4,8,11,0,2,0,7,10,0,6,3] [] Required := by
  refine advance 1 3 ?_ step265157
  decide +kernel

theorem step177235 : Forces 13 101 12 [1,4,8,0,11,2,0,7,10,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step177236 : Forces 13 101 12 [1,4,8,0,0,2,11,7,10,0,6,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step177237 : Forces 13 101 12 [1,4,8,0,0,2,0,7,10,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step110321 : Forces 13 101 11 [1,4,8,0,0,2,0,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step177233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177234⟩, step177235⟩, True.intro⟩, step177236⟩, True.intro⟩, True.intro⟩, step177237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110322 : Forces 13 101 11 [1,4,8,0,0,2,0,7,0,10,6,3] [] Required := by
  refine priced 2 [(1,p 0x264a503c73986922106)] ?_
  decide +kernel

theorem step58055 : Forces 13 101 10 [1,4,8,0,0,2,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step110317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110318⟩, step110319⟩, True.intro⟩, step110320⟩, True.intro⟩, step110321⟩, step110322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26618 : Forces 13 101 9 [1,4,8,0,0,2,0,7,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58055
  decide +kernel

theorem step110323 : Forces 13 101 11 [1,4,0,8,0,2,0,7,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110324 : Forces 13 101 11 [1,4,10,8,0,2,0,7,0,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step177238 : Forces 13 101 12 [1,4,0,8,10,2,0,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step177239 : Forces 13 101 12 [1,4,11,8,10,2,0,7,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step177240 : Forces 13 101 12 [1,4,0,8,10,2,11,7,0,0,6,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step177241 : Forces 13 101 12 [1,4,0,8,10,2,0,7,11,0,6,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step177242 : Forces 13 101 12 [1,4,0,8,10,2,0,7,0,11,6,3] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step110325 : Forces 13 101 11 [1,4,0,8,10,2,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step177238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177240⟩, True.intro⟩, step177241⟩, step177242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177243 : Forces 13 101 12 [1,4,0,8,0,2,10,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step177244 : Forces 13 101 12 [1,4,11,8,0,2,10,7,0,0,6,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step177245 : Forces 13 101 12 [1,4,0,8,11,2,10,7,0,0,6,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step355062 : Forces 13 101 14 [1,4,0,8,0,2,10,7,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355063 : Forces 13 101 14 [1,4,13,8,0,2,10,7,11,0,6,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step355064 : Forces 13 101 14 [1,4,0,8,13,2,10,7,11,0,6,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a40a51c528c3c618830c2),(2,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step355065 : Forces 13 101 14 [1,4,0,8,0,2,10,7,11,13,6,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step265158 : Forces 13 101 13 [1,4,0,8,0,2,10,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step355062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355063⟩, True.intro⟩, step355064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177246 : Forces 13 101 12 [1,4,0,8,0,2,10,7,11,0,6,3] [] Required := by
  refine advance 5 7 ?_ step265158
  decide +kernel

theorem step177247 : Forces 13 101 12 [1,4,0,8,0,2,10,7,0,11,6,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step110326 : Forces 13 101 11 [1,4,0,8,0,2,10,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step177243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177244⟩, True.intro⟩, step177245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177246⟩, step177247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177248 : Forces 13 101 12 [1,4,0,8,0,2,0,7,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265159 : Forces 13 101 13 [1,4,11,8,0,2,0,7,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265160 : Forces 13 101 13 [1,4,11,8,12,2,0,7,10,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step265161 : Forces 13 101 13 [1,4,11,8,0,2,12,7,10,0,6,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step265162 : Forces 13 101 13 [1,4,11,8,0,2,0,7,10,12,6,3] [] Required := by
  refine priced 4 [(1,p 0x1120e61a3148)] ?_
  decide +kernel

theorem step177249 : Forces 13 101 12 [1,4,11,8,0,2,0,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step265159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265160⟩, True.intro⟩, step265161⟩, True.intro⟩, True.intro⟩, step265162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265163 : Forces 13 101 13 [1,4,0,8,11,2,0,7,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step265164 : Forces 13 101 13 [1,4,12,8,11,2,0,7,10,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step265165 : Forces 13 101 13 [1,4,0,8,11,2,12,7,10,0,6,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step265166 : Forces 13 101 13 [1,4,0,8,11,2,0,7,10,12,6,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step177250 : Forces 13 101 12 [1,4,0,8,11,2,0,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step265163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265165⟩, True.intro⟩, True.intro⟩, step265166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265167 : Forces 13 101 13 [1,4,0,8,0,2,11,7,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265168 : Forces 13 101 13 [1,4,12,8,0,2,11,7,10,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step265169 : Forces 13 101 13 [1,4,0,8,12,2,11,7,10,0,6,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step265170 : Forces 13 101 13 [1,4,0,8,0,2,11,7,10,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step177251 : Forces 13 101 12 [1,4,0,8,0,2,11,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step265167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265168⟩, True.intro⟩, step265169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177252 : Forces 13 101 12 [1,4,0,8,0,2,0,7,10,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step110327 : Forces 13 101 11 [1,4,0,8,0,2,0,7,10,0,6,3] [] Required := by
  refine splitGap ?_ step177248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177249⟩, True.intro⟩, step177250⟩, True.intro⟩, step177251⟩, True.intro⟩, True.intro⟩, step177252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177253 : Forces 13 101 12 [1,4,0,8,0,2,0,7,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177254 : Forces 13 101 12 [1,4,11,8,0,2,0,7,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step177255 : Forces 13 101 12 [1,4,0,8,11,2,0,7,0,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step265171 : Forces 13 101 13 [1,4,0,8,0,2,11,7,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265172 : Forces 13 101 13 [1,4,12,8,0,2,11,7,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step265173 : Forces 13 101 13 [1,4,0,8,12,2,11,7,0,10,6,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step265174 : Forces 13 101 13 [1,4,0,8,0,2,11,7,12,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step177256 : Forces 13 101 12 [1,4,0,8,0,2,11,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step265171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265172⟩, True.intro⟩, step265173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265175 : Forces 13 101 13 [1,4,0,8,0,2,0,7,11,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265176 : Forces 13 101 13 [1,4,12,8,0,2,0,7,11,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step355066 : Forces 13 101 14 [1,4,0,8,12,2,0,7,11,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step355067 : Forces 13 101 14 [1,4,13,8,12,2,0,7,11,10,6,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step355068 : Forces 13 101 14 [1,4,0,8,12,2,13,7,11,10,6,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step265177 : Forces 13 101 13 [1,4,0,8,12,2,0,7,11,10,6,3] [] Required := by
  refine splitGap ?_ step355066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265178 : Forces 13 101 13 [1,4,0,8,0,2,12,7,11,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step177257 : Forces 13 101 12 [1,4,0,8,0,2,0,7,11,10,6,3] [] Required := by
  refine splitGap ?_ step265175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265176⟩, True.intro⟩, step265177⟩, True.intro⟩, step265178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110328 : Forces 13 101 11 [1,4,0,8,0,2,0,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step177253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177254⟩, True.intro⟩, step177255⟩, True.intro⟩, step177256⟩, True.intro⟩, step177257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58056 : Forces 13 101 10 [1,4,0,8,0,2,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step110323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110324⟩, True.intro⟩, step110325⟩, True.intro⟩, step110326⟩, True.intro⟩, step110327⟩, step110328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26619 : Forces 13 101 9 [1,4,0,8,0,2,0,7,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58056
  decide +kernel

theorem step177258 : Forces 13 101 12 [1,4,0,0,8,2,0,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265179 : Forces 13 101 13 [1,4,11,0,8,2,0,7,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step265180 : Forces 13 101 13 [1,4,11,12,8,2,0,7,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step265181 : Forces 13 101 13 [1,4,11,0,8,2,12,7,0,0,6,3] [] Required := by
  refine priced 10006 [(455,p 0xcb26250292712930949478e41862083102),(1818,p 0x194c94a02908)] ?_
  decide +kernel

theorem step355069 : Forces 13 101 14 [1,4,11,0,8,2,0,7,12,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355070 : Forces 13 101 14 [1,4,11,13,8,2,0,7,12,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355071 : Forces 13 101 14 [1,4,11,0,8,2,13,7,12,0,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step355072 : Forces 13 101 14 [1,4,11,0,8,2,0,7,12,13,6,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step265182 : Forces 13 101 13 [1,4,11,0,8,2,0,7,12,0,6,3] [] Required := by
  refine splitGap ?_ step355069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355070⟩, True.intro⟩, True.intro⟩, step355071⟩, True.intro⟩, True.intro⟩, step355072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355073 : Forces 13 101 14 [1,4,11,0,8,2,0,7,0,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step355074 : Forces 13 101 14 [1,4,11,13,8,2,0,7,0,12,6,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step355075 : Forces 13 101 14 [1,4,11,0,8,2,13,7,0,12,6,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step406887 : Forces 13 101 15 [1,4,11,0,8,2,0,7,13,12,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406888 : Forces 13 101 15 [1,4,11,14,8,2,0,7,13,12,6,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step406889 : Forces 13 101 15 [1,4,11,0,8,2,14,7,13,12,6,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step355076 : Forces 13 101 14 [1,4,11,0,8,2,0,7,13,12,6,3] [] Required := by
  refine splitGap ?_ step406887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406888⟩, True.intro⟩, True.intro⟩, step406889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265183 : Forces 13 101 13 [1,4,11,0,8,2,0,7,0,12,6,3] [] Required := by
  refine splitGap ?_ step355073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355074⟩, True.intro⟩, True.intro⟩, step355075⟩, True.intro⟩, step355076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177259 : Forces 13 101 12 [1,4,11,0,8,2,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step265179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265180⟩, True.intro⟩, True.intro⟩, step265181⟩, True.intro⟩, step265182⟩, step265183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177260 : Forces 13 101 12 [1,4,0,11,8,2,0,7,0,0,6,3] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step177261 : Forces 13 101 12 [1,4,0,0,8,2,11,7,0,0,6,3] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x32a92940d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step265184 : Forces 13 101 13 [1,4,0,0,8,2,0,7,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step355077 : Forces 13 101 14 [1,4,12,0,8,2,0,7,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355078 : Forces 13 101 14 [1,4,12,13,8,2,0,7,11,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step406890 : Forces 13 101 15 [1,4,12,0,8,2,13,7,11,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406891 : Forces 13 101 15 [1,4,12,14,8,2,13,7,11,0,6,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step406892 : Forces 13 101 15 [1,4,12,0,8,2,13,7,11,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step355079 : Forces 13 101 14 [1,4,12,0,8,2,13,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step406890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406893 : Forces 13 101 15 [1,4,12,0,8,2,0,7,11,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406894 : Forces 13 101 15 [1,4,12,14,8,2,0,7,11,13,6,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step406895 : Forces 13 101 15 [1,4,12,0,8,2,14,7,11,13,6,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step355080 : Forces 13 101 14 [1,4,12,0,8,2,0,7,11,13,6,3] [] Required := by
  refine splitGap ?_ step406893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406894⟩, True.intro⟩, True.intro⟩, step406895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265185 : Forces 13 101 13 [1,4,12,0,8,2,0,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step355077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355078⟩, True.intro⟩, True.intro⟩, step355079⟩, True.intro⟩, True.intro⟩, step355080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265186 : Forces 13 101 13 [1,4,0,12,8,2,0,7,11,0,6,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step355081 : Forces 13 101 14 [1,4,0,0,8,2,12,7,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step355082 : Forces 13 101 14 [1,4,13,0,8,2,12,7,11,0,6,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step355083 : Forces 13 101 14 [1,4,0,13,8,2,12,7,11,0,6,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step355084 : Forces 13 101 14 [1,4,0,0,8,2,12,7,11,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step265187 : Forces 13 101 13 [1,4,0,0,8,2,12,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step355081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355082⟩, step355083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265188 : Forces 13 101 13 [1,4,0,0,8,2,0,7,11,12,6,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step177262 : Forces 13 101 12 [1,4,0,0,8,2,0,7,11,0,6,3] [] Required := by
  refine splitGap ?_ step265184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265185⟩, step265186⟩, True.intro⟩, True.intro⟩, step265187⟩, True.intro⟩, True.intro⟩, step265188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265189 : Forces 13 101 13 [1,4,0,0,8,2,0,7,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265190 : Forces 13 101 13 [1,4,12,0,8,2,0,7,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step265191 : Forces 13 101 13 [1,4,0,12,8,2,0,7,0,11,6,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step265192 : Forces 13 101 13 [1,4,0,0,8,2,12,7,0,11,6,3] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step355085 : Forces 13 101 14 [1,4,0,0,8,2,0,7,12,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355086 : Forces 13 101 14 [1,4,13,0,8,2,0,7,12,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step355087 : Forces 13 101 14 [1,4,0,13,8,2,0,7,12,11,6,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step355088 : Forces 13 101 14 [1,4,0,0,8,2,13,7,12,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step265193 : Forces 13 101 13 [1,4,0,0,8,2,0,7,12,11,6,3] [] Required := by
  refine splitGap ?_ step355085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355086⟩, step355087⟩, True.intro⟩, True.intro⟩, step355088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177263 : Forces 13 101 12 [1,4,0,0,8,2,0,7,0,11,6,3] [] Required := by
  refine splitGap ?_ step265189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265190⟩, step265191⟩, True.intro⟩, True.intro⟩, step265192⟩, True.intro⟩, step265193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110329 : Forces 13 101 11 [1,4,0,0,8,2,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step177258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177259⟩, step177260⟩, True.intro⟩, True.intro⟩, step177261⟩, True.intro⟩, step177262⟩, step177263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58057 : Forces 13 101 10 [1,4,0,0,8,2,0,7,0,0,6,3] [] Required := by
  refine advance 4 6 ?_ step110329
  decide +kernel

theorem step26620 : Forces 13 101 9 [1,4,0,0,8,2,0,7,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58057
  decide +kernel

theorem step177264 : Forces 13 101 12 [1,4,0,0,0,2,8,7,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step177265 : Forces 13 101 12 [1,4,11,0,0,2,8,7,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step265194 : Forces 13 101 13 [1,4,0,11,0,2,8,7,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step265195 : Forces 13 101 13 [1,4,12,11,0,2,8,7,0,0,6,3] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step265196 : Forces 13 101 13 [1,4,0,11,12,2,8,7,0,0,6,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(1250,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step265197 : Forces 13 101 13 [1,4,0,11,0,2,8,7,12,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x326292294822394824418820c2),(1,p 0xb528314a1c318818c2)] ?_
  decide +kernel

theorem step355089 : Forces 13 101 14 [1,4,0,11,0,2,8,7,0,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355090 : Forces 13 101 14 [1,4,13,11,0,2,8,7,0,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step355091 : Forces 13 101 14 [1,4,0,11,13,2,8,7,0,12,6,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step355092 : Forces 13 101 14 [1,4,0,11,0,2,8,7,13,12,6,3] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step265198 : Forces 13 101 13 [1,4,0,11,0,2,8,7,0,12,6,3] [] Required := by
  refine splitGap ?_ step355089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355090⟩, True.intro⟩, step355091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177266 : Forces 13 101 12 [1,4,0,11,0,2,8,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step265194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265195⟩, True.intro⟩, step265196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265197⟩, step265198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177267 : Forces 13 101 12 [1,4,0,0,11,2,8,7,0,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step177268 : Forces 13 101 12 [1,4,0,0,0,2,8,7,11,0,6,3] [] Required := by
  refine priced 10003 [(122,p 0x19314918a40c51c628c4d344718838c2),(1098,p 0x64c524529044d24418820c2),(487,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step177269 : Forces 13 101 12 [1,4,0,0,0,2,8,7,0,11,6,3] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step110330 : Forces 13 101 11 [1,4,0,0,0,2,8,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step177264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177265⟩, step177266⟩, step177267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177268⟩, step177269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58058 : Forces 13 101 10 [1,4,0,0,0,2,8,7,0,0,6,3] [] Required := by
  refine advance 5 7 ?_ step110330
  decide +kernel

theorem step26621 : Forces 13 101 9 [1,4,0,0,0,2,8,7,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58058
  decide +kernel

theorem step110331 : Forces 13 101 11 [1,4,0,0,0,2,0,7,8,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110332 : Forces 13 101 11 [1,4,10,0,0,2,0,7,8,0,6,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step177270 : Forces 13 101 12 [1,4,0,10,0,2,0,7,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177271 : Forces 13 101 12 [1,4,11,10,0,2,0,7,8,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step265199 : Forces 13 101 13 [1,4,0,10,11,2,0,7,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step265200 : Forces 13 101 13 [1,4,12,10,11,2,0,7,8,0,6,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c8)] ?_
  decide +kernel

theorem step265201 : Forces 13 101 13 [1,4,0,10,11,2,12,7,8,0,6,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step265202 : Forces 13 101 13 [1,4,0,10,11,2,0,7,8,12,6,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step177272 : Forces 13 101 12 [1,4,0,10,11,2,0,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step265199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265201⟩, True.intro⟩, True.intro⟩, step265202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265203 : Forces 13 101 13 [1,4,0,10,0,2,11,7,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265204 : Forces 13 101 13 [1,4,12,10,0,2,11,7,8,0,6,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step265205 : Forces 13 101 13 [1,4,0,10,12,2,11,7,8,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40b51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step265206 : Forces 13 101 13 [1,4,0,10,0,2,11,7,8,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step177273 : Forces 13 101 12 [1,4,0,10,0,2,11,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step265203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265204⟩, True.intro⟩, step265205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265207 : Forces 13 101 13 [1,4,0,10,0,2,0,7,8,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265208 : Forces 13 101 13 [1,4,12,10,0,2,0,7,8,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step355093 : Forces 13 101 14 [1,4,0,10,12,2,0,7,8,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step355094 : Forces 13 101 14 [1,4,13,10,12,2,0,7,8,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step355095 : Forces 13 101 14 [1,4,0,10,12,2,13,7,8,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step265209 : Forces 13 101 13 [1,4,0,10,12,2,0,7,8,11,6,3] [] Required := by
  refine splitGap ?_ step355093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265210 : Forces 13 101 13 [1,4,0,10,0,2,12,7,8,11,6,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step177274 : Forces 13 101 12 [1,4,0,10,0,2,0,7,8,11,6,3] [] Required := by
  refine splitGap ?_ step265207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265208⟩, True.intro⟩, step265209⟩, True.intro⟩, step265210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110333 : Forces 13 101 11 [1,4,0,10,0,2,0,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step177270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177271⟩, True.intro⟩, step177272⟩, True.intro⟩, step177273⟩, True.intro⟩, True.intro⟩, step177274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177275 : Forces 13 101 12 [1,4,0,0,10,2,0,7,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step177276 : Forces 13 101 12 [1,4,11,0,10,2,0,7,8,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step355096 : Forces 13 101 14 [1,4,0,11,10,2,0,7,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355097 : Forces 13 101 14 [1,4,13,11,10,2,0,7,8,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355098 : Forces 13 101 14 [1,4,0,11,10,2,13,7,8,0,6,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step355099 : Forces 13 101 14 [1,4,0,11,10,2,0,7,8,13,6,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step265211 : Forces 13 101 13 [1,4,0,11,10,2,0,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step355096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355098⟩, True.intro⟩, True.intro⟩, step355099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177277 : Forces 13 101 12 [1,4,0,11,10,2,0,7,8,0,6,3] [] Required := by
  refine advance 4 6 ?_ step265211
  decide +kernel

theorem step177278 : Forces 13 101 12 [1,4,0,0,10,2,11,7,8,0,6,3] [] Required := by
  refine priced 9997 [(370,p 0x64c52462902d4714a31134618830c2),(741,p 0x19314914a40d24418820c2),(370,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step355100 : Forces 13 101 14 [1,4,0,0,10,2,0,7,8,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355101 : Forces 13 101 14 [1,4,13,0,10,2,0,7,8,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step355102 : Forces 13 101 14 [1,4,0,13,10,2,0,7,8,11,6,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step355103 : Forces 13 101 14 [1,4,0,0,10,2,13,7,8,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step265212 : Forces 13 101 13 [1,4,0,0,10,2,0,7,8,11,6,3] [] Required := by
  refine splitGap ?_ step355100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355101⟩, step355102⟩, True.intro⟩, True.intro⟩, step355103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177279 : Forces 13 101 12 [1,4,0,0,10,2,0,7,8,11,6,3] [] Required := by
  refine advance 4 6 ?_ step265212
  decide +kernel

theorem step110334 : Forces 13 101 11 [1,4,0,0,10,2,0,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step177275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177276⟩, step177277⟩, True.intro⟩, True.intro⟩, step177278⟩, True.intro⟩, True.intro⟩, step177279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110335 : Forces 13 101 11 [1,4,0,0,0,2,10,7,8,0,6,3] [] Required := by
  refine priced 9999 [(119,p 0x19314918a40c51c628c5533c718838c2),(1071,p 0x64c524529044d24418820c2),(596,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step110336 : Forces 13 101 11 [1,4,0,0,0,2,0,7,8,10,6,3] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step58059 : Forces 13 101 10 [1,4,0,0,0,2,0,7,8,0,6,3] [] Required := by
  refine splitGap ?_ step110331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110332⟩, step110333⟩, step110334⟩, True.intro⟩, step110335⟩, True.intro⟩, True.intro⟩, step110336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26622 : Forces 13 101 9 [1,4,0,0,0,2,0,7,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58059
  decide +kernel

theorem step110337 : Forces 13 101 11 [1,4,0,0,0,2,0,7,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110338 : Forces 13 101 11 [1,4,10,0,0,2,0,7,0,8,6,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step177280 : Forces 13 101 12 [1,4,0,10,0,2,0,7,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177281 : Forces 13 101 12 [1,4,11,10,0,2,0,7,0,8,6,3] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step265213 : Forces 13 101 13 [1,4,0,10,11,2,0,7,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265214 : Forces 13 101 13 [1,4,12,10,11,2,0,7,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265215 : Forces 13 101 13 [1,4,0,10,11,2,12,7,0,8,6,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step433390 : Forces 13 101 16 [1,4,0,10,11,2,0,7,12,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step433391 : Forces 13 101 16 [1,4,15,10,11,2,0,7,12,8,6,3] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step433392 : Forces 13 101 16 [1,4,0,10,11,2,15,7,12,8,6,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step406896 : Forces 13 101 15 [1,4,0,10,11,2,0,7,12,8,6,3] [] Required := by
  refine splitGap ?_ step433390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355104 : Forces 13 101 14 [1,4,0,10,11,2,0,7,12,8,6,3] [] Required := by
  refine advance 9 11 ?_ step406896
  decide +kernel

theorem step265216 : Forces 13 101 13 [1,4,0,10,11,2,0,7,12,8,6,3] [] Required := by
  refine advance 4 6 ?_ step355104
  decide +kernel

theorem step177282 : Forces 13 101 12 [1,4,0,10,11,2,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step265213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265215⟩, True.intro⟩, step265216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265217 : Forces 13 101 13 [1,4,0,10,0,2,11,7,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265218 : Forces 13 101 13 [1,4,12,10,0,2,11,7,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265219 : Forces 13 101 13 [1,4,0,10,12,2,11,7,0,8,6,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265220 : Forces 13 101 13 [1,4,0,10,0,2,11,7,12,8,6,3] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step177283 : Forces 13 101 12 [1,4,0,10,0,2,11,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step265217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265218⟩, True.intro⟩, step265219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265221 : Forces 13 101 13 [1,4,0,10,0,2,0,7,11,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265222 : Forces 13 101 13 [1,4,12,10,0,2,0,7,11,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step265223 : Forces 13 101 13 [1,4,0,10,12,2,0,7,11,8,6,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step265224 : Forces 13 101 13 [1,4,0,10,0,2,12,7,11,8,6,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step177284 : Forces 13 101 12 [1,4,0,10,0,2,0,7,11,8,6,3] [] Required := by
  refine splitGap ?_ step265221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265222⟩, True.intro⟩, step265223⟩, True.intro⟩, step265224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110339 : Forces 13 101 11 [1,4,0,10,0,2,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step177280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177281⟩, True.intro⟩, step177282⟩, True.intro⟩, step177283⟩, True.intro⟩, step177284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177285 : Forces 13 101 12 [1,4,0,0,10,2,0,7,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177286 : Forces 13 101 12 [1,4,11,0,10,2,0,7,0,8,6,3] [] Required := by
  refine priced 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step355105 : Forces 13 101 14 [1,4,0,11,10,2,0,7,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step355106 : Forces 13 101 14 [1,4,13,11,10,2,0,7,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step355107 : Forces 13 101 14 [1,4,0,11,10,2,13,7,0,8,6,3] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step355108 : Forces 13 101 14 [1,4,0,11,10,2,0,7,13,8,6,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step265225 : Forces 13 101 13 [1,4,0,11,10,2,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step355105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355107⟩, True.intro⟩, step355108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177287 : Forces 13 101 12 [1,4,0,11,10,2,0,7,0,8,6,3] [] Required := by
  refine advance 4 6 ?_ step265225
  decide +kernel

theorem step177288 : Forces 13 101 12 [1,4,0,0,10,2,11,7,0,8,6,3] [] Required := by
  refine priced 10001 [(667,p 0x19292812938d1c318818c2),(2666,p 0x14948d1c318818c2)] ?_
  decide +kernel

theorem step355109 : Forces 13 101 14 [1,4,0,0,10,2,0,7,11,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355110 : Forces 13 101 14 [1,4,13,0,10,2,0,7,11,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step355111 : Forces 13 101 14 [1,4,0,13,10,2,0,7,11,8,6,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step355112 : Forces 13 101 14 [1,4,0,0,10,2,13,7,11,8,6,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step265226 : Forces 13 101 13 [1,4,0,0,10,2,0,7,11,8,6,3] [] Required := by
  refine splitGap ?_ step355109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355110⟩, step355111⟩, True.intro⟩, True.intro⟩, step355112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177289 : Forces 13 101 12 [1,4,0,0,10,2,0,7,11,8,6,3] [] Required := by
  refine advance 4 6 ?_ step265226
  decide +kernel

theorem step110340 : Forces 13 101 11 [1,4,0,0,10,2,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step177285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177286⟩, step177287⟩, True.intro⟩, True.intro⟩, step177288⟩, True.intro⟩, step177289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110341 : Forces 13 101 11 [1,4,0,0,0,2,10,7,0,8,6,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step110342 : Forces 13 101 11 [1,4,0,0,0,2,0,7,10,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step58060 : Forces 13 101 10 [1,4,0,0,0,2,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step110337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110338⟩, step110339⟩, step110340⟩, True.intro⟩, step110341⟩, True.intro⟩, step110342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26623 : Forces 13 101 9 [1,4,0,0,0,2,0,7,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step58060
  decide +kernel

theorem step12063 : Forces 13 101 8 [1,4,0,0,0,2,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step26617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26618⟩, step26619⟩, step26620⟩, True.intro⟩, step26621⟩, True.intro⟩, step26622⟩, step26623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26624 : Forces 13 101 9 [1,4,0,0,0,2,0,0,7,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110343 : Forces 13 101 11 [1,4,8,0,0,2,0,0,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step177290 : Forces 13 101 12 [1,4,8,10,0,2,0,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step177291 : Forces 13 101 12 [1,4,8,10,11,2,0,0,7,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step177292 : Forces 13 101 12 [1,4,8,10,0,2,11,0,7,0,6,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step177293 : Forces 13 101 12 [1,4,8,10,0,2,0,11,7,0,6,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step177294 : Forces 13 101 12 [1,4,8,10,0,2,0,0,7,11,6,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step110344 : Forces 13 101 11 [1,4,8,10,0,2,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step177290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177291⟩, True.intro⟩, step177292⟩, step177293⟩, True.intro⟩, step177294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110345 : Forces 13 101 11 [1,4,8,0,10,2,0,0,7,0,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step110346 : Forces 13 101 11 [1,4,8,0,0,2,10,0,7,0,6,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step177295 : Forces 13 101 12 [1,4,8,0,0,2,0,10,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step406897 : Forces 13 101 15 [1,4,8,11,0,2,0,10,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step406898 : Forces 13 101 15 [1,4,8,11,14,2,0,10,7,0,6,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step406899 : Forces 13 101 15 [1,4,8,11,0,2,14,10,7,0,6,3] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step406900 : Forces 13 101 15 [1,4,8,11,0,2,0,10,7,14,6,3] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step355113 : Forces 13 101 14 [1,4,8,11,0,2,0,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step406897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406898⟩, True.intro⟩, step406899⟩, True.intro⟩, True.intro⟩, step406900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265227 : Forces 13 101 13 [1,4,8,11,0,2,0,10,7,0,6,3] [] Required := by
  refine advance 0 3 ?_ step355113
  decide +kernel

theorem step177296 : Forces 13 101 12 [1,4,8,11,0,2,0,10,7,0,6,3] [] Required := by
  refine advance 1 3 ?_ step265227
  decide +kernel

theorem step177297 : Forces 13 101 12 [1,4,8,0,11,2,0,10,7,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step177298 : Forces 13 101 12 [1,4,8,0,0,2,11,10,7,0,6,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step177299 : Forces 13 101 12 [1,4,8,0,0,2,0,10,7,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step110347 : Forces 13 101 11 [1,4,8,0,0,2,0,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step177295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177296⟩, step177297⟩, True.intro⟩, step177298⟩, True.intro⟩, True.intro⟩, step177299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110348 : Forces 13 101 11 [1,4,8,0,0,2,0,0,7,10,6,3] [] Required := by
  refine priced 2 [(1,p 0x4cf1ce61a2108)] ?_
  decide +kernel

theorem step58061 : Forces 13 101 10 [1,4,8,0,0,2,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step110343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110344⟩, step110345⟩, True.intro⟩, step110346⟩, step110347⟩, True.intro⟩, step110348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26625 : Forces 13 101 9 [1,4,8,0,0,2,0,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58061
  decide +kernel

end Pure13L101
