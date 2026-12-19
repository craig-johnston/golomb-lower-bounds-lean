import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88033 : Forces 13 101 10 [1,6,0,0,8,4,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step150252 : Forces 13 101 11 [1,6,9,0,8,4,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step150253 : Forces 13 101 11 [1,6,9,10,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step150254 : Forces 13 101 11 [1,6,9,0,8,4,10,0,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c84202108),(6667,p 0x4c84202108)] ?_
  decide +kernel

theorem step229302 : Forces 13 101 12 [1,6,9,0,8,4,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step229303 : Forces 13 101 12 [1,6,9,11,8,4,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step229304 : Forces 13 101 12 [1,6,9,0,8,4,11,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step390292 : Forces 13 101 14 [1,6,9,0,8,4,0,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390293 : Forces 13 101 14 [1,6,9,13,8,4,0,10,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step426066 : Forces 13 101 15 [1,6,9,0,8,4,13,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426067 : Forces 13 101 15 [1,6,9,14,8,4,13,10,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step426068 : Forces 13 101 15 [1,6,9,0,8,4,13,10,11,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step390294 : Forces 13 101 14 [1,6,9,0,8,4,13,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step426066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390295 : Forces 13 101 14 [1,6,9,0,8,4,0,10,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323120 : Forces 13 101 13 [1,6,9,0,8,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step390292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390293⟩, True.intro⟩, True.intro⟩, step390294⟩, True.intro⟩, True.intro⟩, step390295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229305 : Forces 13 101 12 [1,6,9,0,8,4,0,10,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323120
  decide +kernel

theorem step229306 : Forces 13 101 12 [1,6,9,0,8,4,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150255 : Forces 13 101 11 [1,6,9,0,8,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229303⟩, True.intro⟩, True.intro⟩, step229304⟩, True.intro⟩, step229305⟩, step229306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229307 : Forces 13 101 12 [1,6,9,0,8,4,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step229308 : Forces 13 101 12 [1,6,9,11,8,4,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step229309 : Forces 13 101 12 [1,6,9,0,8,4,11,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step390296 : Forces 13 101 14 [1,6,9,0,8,4,0,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390297 : Forces 13 101 14 [1,6,9,13,8,4,0,11,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step426069 : Forces 13 101 15 [1,6,9,0,8,4,13,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426070 : Forces 13 101 15 [1,6,9,14,8,4,13,11,10,0,3,2] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step426071 : Forces 13 101 15 [1,6,9,0,8,4,13,11,10,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step390298 : Forces 13 101 14 [1,6,9,0,8,4,13,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step426069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390299 : Forces 13 101 14 [1,6,9,0,8,4,0,11,10,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323121 : Forces 13 101 13 [1,6,9,0,8,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step390296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390297⟩, True.intro⟩, True.intro⟩, step390298⟩, True.intro⟩, True.intro⟩, step390299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229310 : Forces 13 101 12 [1,6,9,0,8,4,0,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323121
  decide +kernel

theorem step229311 : Forces 13 101 12 [1,6,9,0,8,4,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150256 : Forces 13 101 11 [1,6,9,0,8,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229308⟩, True.intro⟩, True.intro⟩, step229309⟩, step229310⟩, True.intro⟩, step229311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150257 : Forces 13 101 11 [1,6,9,0,8,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88034 : Forces 13 101 10 [1,6,9,0,8,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150253⟩, True.intro⟩, True.intro⟩, step150254⟩, step150255⟩, step150256⟩, step150257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150258 : Forces 13 101 11 [1,6,0,9,8,4,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step150259 : Forces 13 101 11 [1,6,10,9,8,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step229312 : Forces 13 101 12 [1,6,0,9,8,4,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step229313 : Forces 13 101 12 [1,6,11,9,8,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step229314 : Forces 13 101 12 [1,6,0,9,8,4,10,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step390300 : Forces 13 101 14 [1,6,0,9,8,4,10,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390301 : Forces 13 101 14 [1,6,13,9,8,4,10,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step442158 : Forces 13 101 16 [1,6,0,9,8,4,10,13,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442159 : Forces 13 101 16 [1,6,15,9,8,4,10,13,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step442160 : Forces 13 101 16 [1,6,0,9,8,4,10,13,11,15,3,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step426072 : Forces 13 101 15 [1,6,0,9,8,4,10,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step442158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390302 : Forces 13 101 14 [1,6,0,9,8,4,10,13,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426072
  decide +kernel

theorem step390303 : Forces 13 101 14 [1,6,0,9,8,4,10,0,11,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x842018c6)] ?_
  decide +kernel

theorem step323122 : Forces 13 101 13 [1,6,0,9,8,4,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step390300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390302⟩, True.intro⟩, step390303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229315 : Forces 13 101 12 [1,6,0,9,8,4,10,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323122
  decide +kernel

theorem step229316 : Forces 13 101 12 [1,6,0,9,8,4,10,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150260 : Forces 13 101 11 [1,6,0,9,8,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229314⟩, step229315⟩, step229316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229317 : Forces 13 101 12 [1,6,0,9,8,4,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step229318 : Forces 13 101 12 [1,6,11,9,8,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step229319 : Forces 13 101 12 [1,6,0,9,8,4,11,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step229320 : Forces 13 101 12 [1,6,0,9,8,4,0,10,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step390304 : Forces 13 101 14 [1,6,0,9,8,4,0,10,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step390305 : Forces 13 101 14 [1,6,13,9,8,4,0,10,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839439c8),(1,p 0x25291e39cc)] ?_
  decide +kernel

theorem step390306 : Forces 13 101 14 [1,6,0,9,8,4,13,10,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step442161 : Forces 13 101 16 [1,6,0,9,8,4,0,10,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step442162 : Forces 13 101 16 [1,6,15,9,8,4,0,10,13,11,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step442163 : Forces 13 101 16 [1,6,0,9,8,4,15,10,13,11,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step426073 : Forces 13 101 15 [1,6,0,9,8,4,0,10,13,11,3,2] [] Required := by
  refine splitGap ?_ step442161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390307 : Forces 13 101 14 [1,6,0,9,8,4,0,10,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426073
  decide +kernel

theorem step323123 : Forces 13 101 13 [1,6,0,9,8,4,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step390304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390306⟩, True.intro⟩, step390307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229321 : Forces 13 101 12 [1,6,0,9,8,4,0,10,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step323123
  decide +kernel

theorem step150261 : Forces 13 101 11 [1,6,0,9,8,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229319⟩, True.intro⟩, step229320⟩, step229321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229322 : Forces 13 101 12 [1,6,0,9,8,4,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step229323 : Forces 13 101 12 [1,6,11,9,8,4,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step390308 : Forces 13 101 14 [1,6,0,9,8,4,11,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390309 : Forces 13 101 14 [1,6,13,9,8,4,11,0,10,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a),(666,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step390310 : Forces 13 101 14 [1,6,0,9,8,4,11,13,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step390311 : Forces 13 101 14 [1,6,0,9,8,4,11,0,10,13,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step323124 : Forces 13 101 13 [1,6,0,9,8,4,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step390308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390310⟩, True.intro⟩, step390311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229324 : Forces 13 101 12 [1,6,0,9,8,4,11,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323124
  decide +kernel

theorem step229325 : Forces 13 101 12 [1,6,0,9,8,4,0,11,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step229326 : Forces 13 101 12 [1,6,0,9,8,4,0,0,10,11,3,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step150262 : Forces 13 101 11 [1,6,0,9,8,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229324⟩, step229325⟩, True.intro⟩, step229326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150263 : Forces 13 101 11 [1,6,0,9,8,4,0,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step88035 : Forces 13 101 10 [1,6,0,9,8,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150260⟩, step150261⟩, step150262⟩, step150263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150264 : Forces 13 101 11 [1,6,0,0,8,4,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step150265 : Forces 13 101 11 [1,6,10,0,8,4,9,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step229327 : Forces 13 101 12 [1,6,0,10,8,4,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step229328 : Forces 13 101 12 [1,6,11,10,8,4,9,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step426074 : Forces 13 101 15 [1,6,0,10,8,4,9,11,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step426075 : Forces 13 101 15 [1,6,14,10,8,4,9,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step442164 : Forces 13 101 16 [1,6,0,10,8,4,9,11,14,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442165 : Forces 13 101 16 [1,6,15,10,8,4,9,11,14,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step442166 : Forces 13 101 16 [1,6,0,10,8,4,9,11,14,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step426076 : Forces 13 101 15 [1,6,0,10,8,4,9,11,14,0,3,2] [] Required := by
  refine splitGap ?_ step442164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442167 : Forces 13 101 16 [1,6,0,10,8,4,9,11,0,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442168 : Forces 13 101 16 [1,6,15,10,8,4,9,11,0,14,3,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step442169 : Forces 13 101 16 [1,6,0,10,8,4,9,11,15,14,3,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step426077 : Forces 13 101 15 [1,6,0,10,8,4,9,11,0,14,3,2] [] Required := by
  refine splitGap ?_ step442167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390312 : Forces 13 101 14 [1,6,0,10,8,4,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step426074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426076⟩, step426077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323125 : Forces 13 101 13 [1,6,0,10,8,4,9,11,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390312
  decide +kernel

theorem step229329 : Forces 13 101 12 [1,6,0,10,8,4,9,11,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323125
  decide +kernel

theorem step426078 : Forces 13 101 15 [1,6,0,10,8,4,9,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426079 : Forces 13 101 15 [1,6,14,10,8,4,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step442170 : Forces 13 101 16 [1,6,0,10,8,4,9,14,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442171 : Forces 13 101 16 [1,6,15,10,8,4,9,14,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step442172 : Forces 13 101 16 [1,6,0,10,8,4,9,14,11,15,3,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step426080 : Forces 13 101 15 [1,6,0,10,8,4,9,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step442170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442173 : Forces 13 101 16 [1,6,0,10,8,4,9,0,11,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step442174 : Forces 13 101 16 [1,6,15,10,8,4,9,0,11,14,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step442175 : Forces 13 101 16 [1,6,0,10,8,4,9,15,11,14,3,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step426081 : Forces 13 101 15 [1,6,0,10,8,4,9,0,11,14,3,2] [] Required := by
  refine splitGap ?_ step442173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390313 : Forces 13 101 14 [1,6,0,10,8,4,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step426078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426080⟩, True.intro⟩, step426081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323126 : Forces 13 101 13 [1,6,0,10,8,4,9,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390313
  decide +kernel

theorem step229330 : Forces 13 101 12 [1,6,0,10,8,4,9,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323126
  decide +kernel

theorem step229331 : Forces 13 101 12 [1,6,0,10,8,4,9,0,0,11,3,2] [] Required := by
  refine priced 5002 [(278,p 0x329928388418420a34518828c2),(1111,p 0x1344841c18c6),(1111,p 0x4c842018c6)] ?_
  decide +kernel

theorem step150266 : Forces 13 101 11 [1,6,0,10,8,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229329⟩, step229330⟩, step229331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229332 : Forces 13 101 12 [1,6,0,0,8,4,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step229333 : Forces 13 101 12 [1,6,11,0,8,4,9,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step229334 : Forces 13 101 12 [1,6,0,11,8,4,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step229335 : Forces 13 101 12 [1,6,0,0,8,4,9,10,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step229336 : Forces 13 101 12 [1,6,0,0,8,4,9,10,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x25291618c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step150267 : Forces 13 101 11 [1,6,0,0,8,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229333⟩, step229334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229335⟩, step229336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229337 : Forces 13 101 12 [1,6,0,0,8,4,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step426082 : Forces 13 101 15 [1,6,11,0,8,4,9,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step442176 : Forces 13 101 16 [1,6,11,14,8,4,9,0,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442177 : Forces 13 101 16 [1,6,11,14,8,4,9,15,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step442178 : Forces 13 101 16 [1,6,11,14,8,4,9,0,10,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step426083 : Forces 13 101 15 [1,6,11,14,8,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step442176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442177⟩, True.intro⟩, step442178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442179 : Forces 13 101 16 [1,6,11,0,8,4,9,14,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442180 : Forces 13 101 16 [1,6,11,15,8,4,9,14,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step442181 : Forces 13 101 16 [1,6,11,0,8,4,9,14,10,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step426084 : Forces 13 101 15 [1,6,11,0,8,4,9,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step442179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426085 : Forces 13 101 15 [1,6,11,0,8,4,9,0,10,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step390314 : Forces 13 101 14 [1,6,11,0,8,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step426082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426084⟩, True.intro⟩, step426085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323127 : Forces 13 101 13 [1,6,11,0,8,4,9,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390314
  decide +kernel

theorem step229338 : Forces 13 101 12 [1,6,11,0,8,4,9,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323127
  decide +kernel

theorem step426086 : Forces 13 101 15 [1,6,0,11,8,4,9,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426087 : Forces 13 101 15 [1,6,14,11,8,4,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step426088 : Forces 13 101 15 [1,6,0,11,8,4,9,14,10,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step426089 : Forces 13 101 15 [1,6,0,11,8,4,9,0,10,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step390315 : Forces 13 101 14 [1,6,0,11,8,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step426086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426088⟩, True.intro⟩, step426089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323128 : Forces 13 101 13 [1,6,0,11,8,4,9,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step390315
  decide +kernel

theorem step229339 : Forces 13 101 12 [1,6,0,11,8,4,9,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323128
  decide +kernel

theorem step229340 : Forces 13 101 12 [1,6,0,0,8,4,9,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step229341 : Forces 13 101 12 [1,6,0,0,8,4,9,0,10,11,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step150268 : Forces 13 101 11 [1,6,0,0,8,4,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229338⟩, step229339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229340⟩, True.intro⟩, step229341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150269 : Forces 13 101 11 [1,6,0,0,8,4,9,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88036 : Forces 13 101 10 [1,6,0,0,8,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150265⟩, step150266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150267⟩, step150268⟩, step150269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150270 : Forces 13 101 11 [1,6,0,0,8,4,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step229342 : Forces 13 101 12 [1,6,10,0,8,4,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step390316 : Forces 13 101 14 [1,6,10,11,8,4,0,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step390317 : Forces 13 101 14 [1,6,10,11,8,4,13,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step390318 : Forces 13 101 14 [1,6,10,11,8,4,0,9,13,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step390319 : Forces 13 101 14 [1,6,10,11,8,4,0,9,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323129 : Forces 13 101 13 [1,6,10,11,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step390316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390317⟩, True.intro⟩, step390318⟩, step390319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229343 : Forces 13 101 12 [1,6,10,11,8,4,0,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323129
  decide +kernel

theorem step390320 : Forces 13 101 14 [1,6,10,0,8,4,11,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step390321 : Forces 13 101 14 [1,6,10,13,8,4,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step426090 : Forces 13 101 15 [1,6,10,0,8,4,11,9,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426091 : Forces 13 101 15 [1,6,10,14,8,4,11,9,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step426092 : Forces 13 101 15 [1,6,10,0,8,4,11,9,13,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390322 : Forces 13 101 14 [1,6,10,0,8,4,11,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step426090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390323 : Forces 13 101 14 [1,6,10,0,8,4,11,9,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323130 : Forces 13 101 13 [1,6,10,0,8,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step390320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390322⟩, step390323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229344 : Forces 13 101 12 [1,6,10,0,8,4,11,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323130
  decide +kernel

theorem step390324 : Forces 13 101 14 [1,6,10,0,8,4,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426093 : Forces 13 101 15 [1,6,10,13,8,4,0,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426094 : Forces 13 101 15 [1,6,10,13,8,4,14,9,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step426095 : Forces 13 101 15 [1,6,10,13,8,4,0,9,11,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390325 : Forces 13 101 14 [1,6,10,13,8,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step426093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426094⟩, True.intro⟩, True.intro⟩, step426095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390326 : Forces 13 101 14 [1,6,10,0,8,4,13,9,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step390327 : Forces 13 101 14 [1,6,10,0,8,4,0,9,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323131 : Forces 13 101 13 [1,6,10,0,8,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step390324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390325⟩, True.intro⟩, True.intro⟩, step390326⟩, True.intro⟩, True.intro⟩, step390327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229345 : Forces 13 101 12 [1,6,10,0,8,4,0,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323131
  decide +kernel

theorem step229346 : Forces 13 101 12 [1,6,10,0,8,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150271 : Forces 13 101 11 [1,6,10,0,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229343⟩, True.intro⟩, True.intro⟩, step229344⟩, True.intro⟩, step229345⟩, step229346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229347 : Forces 13 101 12 [1,6,0,10,8,4,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step229348 : Forces 13 101 12 [1,6,11,10,8,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step390328 : Forces 13 101 14 [1,6,0,10,8,4,11,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step390329 : Forces 13 101 14 [1,6,13,10,8,4,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step390330 : Forces 13 101 14 [1,6,0,10,8,4,11,9,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step390331 : Forces 13 101 14 [1,6,0,10,8,4,11,9,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323132 : Forces 13 101 13 [1,6,0,10,8,4,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step390328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390330⟩, step390331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229349 : Forces 13 101 12 [1,6,0,10,8,4,11,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323132
  decide +kernel

theorem step390332 : Forces 13 101 14 [1,6,0,10,8,4,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390333 : Forces 13 101 14 [1,6,13,10,8,4,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390334 : Forces 13 101 14 [1,6,0,10,8,4,13,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step390335 : Forces 13 101 14 [1,6,0,10,8,4,0,9,11,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323133 : Forces 13 101 13 [1,6,0,10,8,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step390332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390334⟩, True.intro⟩, True.intro⟩, step390335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229350 : Forces 13 101 12 [1,6,0,10,8,4,0,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323133
  decide +kernel

theorem step390336 : Forces 13 101 14 [1,6,0,10,8,4,0,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442182 : Forces 13 101 16 [1,6,13,10,8,4,0,9,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442183 : Forces 13 101 16 [1,6,13,10,8,4,15,9,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step442184 : Forces 13 101 16 [1,6,13,10,8,4,0,9,15,11,3,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step426096 : Forces 13 101 15 [1,6,13,10,8,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step442182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442183⟩, True.intro⟩, step442184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390337 : Forces 13 101 14 [1,6,13,10,8,4,0,9,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426096
  decide +kernel

theorem step390338 : Forces 13 101 14 [1,6,0,10,8,4,13,9,0,11,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step390339 : Forces 13 101 14 [1,6,0,10,8,4,0,9,13,11,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step323134 : Forces 13 101 13 [1,6,0,10,8,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step390336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390338⟩, True.intro⟩, step390339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229351 : Forces 13 101 12 [1,6,0,10,8,4,0,9,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step323134
  decide +kernel

theorem step150272 : Forces 13 101 11 [1,6,0,10,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229349⟩, True.intro⟩, step229350⟩, step229351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229352 : Forces 13 101 12 [1,6,0,0,8,4,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step390340 : Forces 13 101 14 [1,6,11,0,8,4,10,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step390341 : Forces 13 101 14 [1,6,11,13,8,4,10,9,0,0,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step390342 : Forces 13 101 14 [1,6,11,0,8,4,10,9,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step390343 : Forces 13 101 14 [1,6,11,0,8,4,10,9,0,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step323135 : Forces 13 101 13 [1,6,11,0,8,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step390340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390342⟩, step390343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229353 : Forces 13 101 12 [1,6,11,0,8,4,10,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323135
  decide +kernel

theorem step229354 : Forces 13 101 12 [1,6,0,11,8,4,10,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step390344 : Forces 13 101 14 [1,6,0,0,8,4,10,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390345 : Forces 13 101 14 [1,6,13,0,8,4,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step442185 : Forces 13 101 16 [1,6,0,13,8,4,10,9,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442186 : Forces 13 101 16 [1,6,15,13,8,4,10,9,11,0,3,2] [] Required := by
  refine collision 1 4 5 9 34 ?_
  decide +kernel

theorem step442187 : Forces 13 101 16 [1,6,0,13,8,4,10,9,11,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step426097 : Forces 13 101 15 [1,6,0,13,8,4,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step442185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390346 : Forces 13 101 14 [1,6,0,13,8,4,10,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426097
  decide +kernel

theorem step442188 : Forces 13 101 16 [1,6,0,0,8,4,10,9,11,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step442189 : Forces 13 101 16 [1,6,15,0,8,4,10,9,11,13,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step442190 : Forces 13 101 16 [1,6,0,15,8,4,10,9,11,13,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step426098 : Forces 13 101 15 [1,6,0,0,8,4,10,9,11,13,3,2] [] Required := by
  refine splitGap ?_ step442188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442189⟩, step442190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390347 : Forces 13 101 14 [1,6,0,0,8,4,10,9,11,13,3,2] [] Required := by
  refine advance 5 7 ?_ step426098
  decide +kernel

theorem step323136 : Forces 13 101 13 [1,6,0,0,8,4,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step390344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390345⟩, step390346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229355 : Forces 13 101 12 [1,6,0,0,8,4,10,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323136
  decide +kernel

theorem step229356 : Forces 13 101 12 [1,6,0,0,8,4,10,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150273 : Forces 13 101 11 [1,6,0,0,8,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229353⟩, step229354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229355⟩, step229356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229357 : Forces 13 101 12 [1,6,0,0,8,4,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step390348 : Forces 13 101 14 [1,6,11,0,8,4,0,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426099 : Forces 13 101 15 [1,6,11,13,8,4,0,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426100 : Forces 13 101 15 [1,6,11,13,8,4,14,9,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step426101 : Forces 13 101 15 [1,6,11,13,8,4,0,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step390349 : Forces 13 101 14 [1,6,11,13,8,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step426099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426100⟩, True.intro⟩, True.intro⟩, step426101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390350 : Forces 13 101 14 [1,6,11,0,8,4,13,9,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step390351 : Forces 13 101 14 [1,6,11,0,8,4,0,9,10,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step323137 : Forces 13 101 13 [1,6,11,0,8,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step390348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390349⟩, True.intro⟩, True.intro⟩, step390350⟩, True.intro⟩, True.intro⟩, step390351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229358 : Forces 13 101 12 [1,6,11,0,8,4,0,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323137
  decide +kernel

theorem step229359 : Forces 13 101 12 [1,6,0,11,8,4,0,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step390352 : Forces 13 101 14 [1,6,0,0,8,4,11,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390353 : Forces 13 101 14 [1,6,13,0,8,4,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step426102 : Forces 13 101 15 [1,6,0,13,8,4,11,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426103 : Forces 13 101 15 [1,6,14,13,8,4,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step426104 : Forces 13 101 15 [1,6,0,13,8,4,11,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step390354 : Forces 13 101 14 [1,6,0,13,8,4,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step426102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390355 : Forces 13 101 14 [1,6,0,0,8,4,11,9,10,13,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step323138 : Forces 13 101 13 [1,6,0,0,8,4,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step390352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390353⟩, step390354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229360 : Forces 13 101 12 [1,6,0,0,8,4,11,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323138
  decide +kernel

theorem step390356 : Forces 13 101 14 [1,6,0,0,8,4,0,9,10,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step390357 : Forces 13 101 14 [1,6,13,0,8,4,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step390358 : Forces 13 101 14 [1,6,0,13,8,4,0,9,10,11,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step390359 : Forces 13 101 14 [1,6,0,0,8,4,13,9,10,11,3,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step323139 : Forces 13 101 13 [1,6,0,0,8,4,0,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step390356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390357⟩, step390358⟩, True.intro⟩, True.intro⟩, step390359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229361 : Forces 13 101 12 [1,6,0,0,8,4,0,9,10,11,3,2] [] Required := by
  refine advance 4 6 ?_ step323139
  decide +kernel

theorem step150274 : Forces 13 101 11 [1,6,0,0,8,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step229357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229358⟩, step229359⟩, True.intro⟩, True.intro⟩, step229360⟩, True.intro⟩, True.intro⟩, step229361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150275 : Forces 13 101 11 [1,6,0,0,8,4,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step88037 : Forces 13 101 10 [1,6,0,0,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step150270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150271⟩, step150272⟩, True.intro⟩, True.intro⟩, step150273⟩, True.intro⟩, step150274⟩, step150275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150276 : Forces 13 101 11 [1,6,0,0,8,4,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step229362 : Forces 13 101 12 [1,6,10,0,8,4,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step229363 : Forces 13 101 12 [1,6,10,11,8,4,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step390360 : Forces 13 101 14 [1,6,10,0,8,4,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step390361 : Forces 13 101 14 [1,6,10,13,8,4,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step426105 : Forces 13 101 15 [1,6,10,0,8,4,11,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426106 : Forces 13 101 15 [1,6,10,14,8,4,11,13,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step426107 : Forces 13 101 15 [1,6,10,0,8,4,11,13,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390362 : Forces 13 101 14 [1,6,10,0,8,4,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step426105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390363 : Forces 13 101 14 [1,6,10,0,8,4,11,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323140 : Forces 13 101 13 [1,6,10,0,8,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390362⟩, True.intro⟩, step390363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229364 : Forces 13 101 12 [1,6,10,0,8,4,11,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323140
  decide +kernel

theorem step390364 : Forces 13 101 14 [1,6,10,0,8,4,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426108 : Forces 13 101 15 [1,6,10,13,8,4,0,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426109 : Forces 13 101 15 [1,6,10,13,8,4,14,11,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step426110 : Forces 13 101 15 [1,6,10,13,8,4,0,11,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390365 : Forces 13 101 14 [1,6,10,13,8,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step426108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426109⟩, True.intro⟩, True.intro⟩, step426110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390366 : Forces 13 101 14 [1,6,10,0,8,4,13,11,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step390367 : Forces 13 101 14 [1,6,10,0,8,4,0,11,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323141 : Forces 13 101 13 [1,6,10,0,8,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390365⟩, True.intro⟩, True.intro⟩, step390366⟩, True.intro⟩, True.intro⟩, step390367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229365 : Forces 13 101 12 [1,6,10,0,8,4,0,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323141
  decide +kernel

theorem step229366 : Forces 13 101 12 [1,6,10,0,8,4,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150277 : Forces 13 101 11 [1,6,10,0,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229363⟩, True.intro⟩, True.intro⟩, step229364⟩, step229365⟩, True.intro⟩, step229366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229367 : Forces 13 101 12 [1,6,0,10,8,4,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step229368 : Forces 13 101 12 [1,6,11,10,8,4,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step390368 : Forces 13 101 14 [1,6,0,10,8,4,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390369 : Forces 13 101 14 [1,6,13,10,8,4,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step390370 : Forces 13 101 14 [1,6,0,10,8,4,11,13,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step390371 : Forces 13 101 14 [1,6,0,10,8,4,11,0,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323142 : Forces 13 101 13 [1,6,0,10,8,4,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390370⟩, True.intro⟩, step390371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229369 : Forces 13 101 12 [1,6,0,10,8,4,11,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323142
  decide +kernel

theorem step390372 : Forces 13 101 14 [1,6,0,10,8,4,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390373 : Forces 13 101 14 [1,6,13,10,8,4,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step426111 : Forces 13 101 15 [1,6,0,10,8,4,13,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426112 : Forces 13 101 15 [1,6,14,10,8,4,13,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426113 : Forces 13 101 15 [1,6,0,10,8,4,13,11,9,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step390374 : Forces 13 101 14 [1,6,0,10,8,4,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step426111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390375 : Forces 13 101 14 [1,6,0,10,8,4,0,11,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323143 : Forces 13 101 13 [1,6,0,10,8,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390374⟩, True.intro⟩, True.intro⟩, step390375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229370 : Forces 13 101 12 [1,6,0,10,8,4,0,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323143
  decide +kernel

theorem step390376 : Forces 13 101 14 [1,6,0,10,8,4,0,0,9,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step390377 : Forces 13 101 14 [1,6,13,10,8,4,0,0,9,11,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step390378 : Forces 13 101 14 [1,6,0,10,8,4,13,0,9,11,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step390379 : Forces 13 101 14 [1,6,0,10,8,4,0,13,9,11,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step323144 : Forces 13 101 13 [1,6,0,10,8,4,0,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step390376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390378⟩, step390379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229371 : Forces 13 101 12 [1,6,0,10,8,4,0,0,9,11,3,2] [] Required := by
  refine advance 4 6 ?_ step323144
  decide +kernel

theorem step150278 : Forces 13 101 11 [1,6,0,10,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229369⟩, step229370⟩, True.intro⟩, step229371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229372 : Forces 13 101 12 [1,6,0,0,8,4,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step390380 : Forces 13 101 14 [1,6,11,0,8,4,10,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step442191 : Forces 13 101 16 [1,6,11,13,8,4,10,0,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442192 : Forces 13 101 16 [1,6,11,13,8,4,10,15,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step442193 : Forces 13 101 16 [1,6,11,13,8,4,10,0,9,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step426114 : Forces 13 101 15 [1,6,11,13,8,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step442191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442192⟩, True.intro⟩, step442193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390381 : Forces 13 101 14 [1,6,11,13,8,4,10,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426114
  decide +kernel

theorem step390382 : Forces 13 101 14 [1,6,11,0,8,4,10,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step390383 : Forces 13 101 14 [1,6,11,0,8,4,10,0,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step323145 : Forces 13 101 13 [1,6,11,0,8,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390382⟩, True.intro⟩, step390383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229373 : Forces 13 101 12 [1,6,11,0,8,4,10,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323145
  decide +kernel

theorem step390384 : Forces 13 101 14 [1,6,0,11,8,4,10,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390385 : Forces 13 101 14 [1,6,13,11,8,4,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step390386 : Forces 13 101 14 [1,6,0,11,8,4,10,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step390387 : Forces 13 101 14 [1,6,0,11,8,4,10,0,9,13,3,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step323146 : Forces 13 101 13 [1,6,0,11,8,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step390384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390386⟩, True.intro⟩, step390387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229374 : Forces 13 101 12 [1,6,0,11,8,4,10,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323146
  decide +kernel

theorem step390388 : Forces 13 101 14 [1,6,0,0,8,4,10,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390389 : Forces 13 101 14 [1,6,13,0,8,4,10,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390390 : Forces 13 101 14 [1,6,0,13,8,4,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step390391 : Forces 13 101 14 [1,6,0,0,8,4,10,11,9,13,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step323147 : Forces 13 101 13 [1,6,0,0,8,4,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step390388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390389⟩, step390390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229375 : Forces 13 101 12 [1,6,0,0,8,4,10,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323147
  decide +kernel

theorem step229376 : Forces 13 101 12 [1,6,0,0,8,4,10,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150279 : Forces 13 101 11 [1,6,0,0,8,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step229372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229373⟩, step229374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229375⟩, True.intro⟩, step229376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229377 : Forces 13 101 12 [1,6,0,0,8,4,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step390392 : Forces 13 101 14 [1,6,11,0,8,4,0,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426115 : Forces 13 101 15 [1,6,11,13,8,4,0,10,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426116 : Forces 13 101 15 [1,6,11,13,8,4,14,10,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step426117 : Forces 13 101 15 [1,6,11,13,8,4,0,10,9,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step390393 : Forces 13 101 14 [1,6,11,13,8,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step426115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426116⟩, True.intro⟩, True.intro⟩, step426117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390394 : Forces 13 101 14 [1,6,11,0,8,4,13,10,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step390395 : Forces 13 101 14 [1,6,11,0,8,4,0,10,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step323148 : Forces 13 101 13 [1,6,11,0,8,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step390392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390393⟩, True.intro⟩, True.intro⟩, step390394⟩, True.intro⟩, True.intro⟩, step390395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229378 : Forces 13 101 12 [1,6,11,0,8,4,0,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323148
  decide +kernel

theorem step229379 : Forces 13 101 12 [1,6,0,11,8,4,0,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step390396 : Forces 13 101 14 [1,6,0,0,8,4,11,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390397 : Forces 13 101 14 [1,6,13,0,8,4,11,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step390398 : Forces 13 101 14 [1,6,0,13,8,4,11,10,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step390399 : Forces 13 101 14 [1,6,0,0,8,4,11,10,9,13,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step323149 : Forces 13 101 13 [1,6,0,0,8,4,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step390396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390397⟩, step390398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229380 : Forces 13 101 12 [1,6,0,0,8,4,11,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323149
  decide +kernel

theorem step390400 : Forces 13 101 14 [1,6,0,0,8,4,0,10,9,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step390401 : Forces 13 101 14 [1,6,13,0,8,4,0,10,9,11,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step390402 : Forces 13 101 14 [1,6,0,13,8,4,0,10,9,11,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step390403 : Forces 13 101 14 [1,6,0,0,8,4,13,10,9,11,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step323150 : Forces 13 101 13 [1,6,0,0,8,4,0,10,9,11,3,2] [] Required := by
  refine splitGap ?_ step390400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390401⟩, step390402⟩, True.intro⟩, True.intro⟩, step390403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229381 : Forces 13 101 12 [1,6,0,0,8,4,0,10,9,11,3,2] [] Required := by
  refine advance 4 6 ?_ step323150
  decide +kernel

theorem step150280 : Forces 13 101 11 [1,6,0,0,8,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step229377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229378⟩, step229379⟩, True.intro⟩, True.intro⟩, step229380⟩, True.intro⟩, True.intro⟩, step229381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150281 : Forces 13 101 11 [1,6,0,0,8,4,0,0,9,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step88038 : Forces 13 101 10 [1,6,0,0,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step150276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150277⟩, step150278⟩, True.intro⟩, True.intro⟩, step150279⟩, step150280⟩, True.intro⟩, step150281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88039 : Forces 13 101 10 [1,6,0,0,8,4,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42536 : Forces 13 101 9 [1,6,0,0,8,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88034⟩, step88035⟩, True.intro⟩, True.intro⟩, step88036⟩, step88037⟩, step88038⟩, step88039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88040 : Forces 13 101 10 [1,6,0,0,0,4,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
