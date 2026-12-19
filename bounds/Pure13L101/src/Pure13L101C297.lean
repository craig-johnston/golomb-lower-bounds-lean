import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step109546 : Forces 13 101 11 [1,5,0,0,2,0,0,8,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step176306 : Forces 13 101 12 [1,5,10,0,2,0,0,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step176307 : Forces 13 101 12 [1,5,10,11,2,0,0,8,9,0,4,3] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step264252 : Forces 13 101 13 [1,5,10,0,2,11,0,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step264253 : Forces 13 101 13 [1,5,10,12,2,11,0,8,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step406542 : Forces 13 101 15 [1,5,10,0,2,11,12,8,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406543 : Forces 13 101 15 [1,5,10,14,2,11,12,8,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step406544 : Forces 13 101 15 [1,5,10,0,2,11,12,8,9,14,4,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step354334 : Forces 13 101 14 [1,5,10,0,2,11,12,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step406542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264254 : Forces 13 101 13 [1,5,10,0,2,11,12,8,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354334
  decide +kernel

theorem step264255 : Forces 13 101 13 [1,5,10,0,2,11,0,8,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176308 : Forces 13 101 12 [1,5,10,0,2,11,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step264252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264253⟩, True.intro⟩, True.intro⟩, step264254⟩, True.intro⟩, True.intro⟩, step264255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264256 : Forces 13 101 13 [1,5,10,0,2,0,11,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264257 : Forces 13 101 13 [1,5,10,12,2,0,11,8,9,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step354335 : Forces 13 101 14 [1,5,10,0,2,12,11,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step354336 : Forces 13 101 14 [1,5,10,13,2,12,11,8,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step354337 : Forces 13 101 14 [1,5,10,0,2,12,11,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step264258 : Forces 13 101 13 [1,5,10,0,2,12,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step354335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264259 : Forces 13 101 13 [1,5,10,0,2,0,11,8,9,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176309 : Forces 13 101 12 [1,5,10,0,2,0,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step264256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264257⟩, True.intro⟩, step264258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176310 : Forces 13 101 12 [1,5,10,0,2,0,0,8,9,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109547 : Forces 13 101 11 [1,5,10,0,2,0,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step176306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176307⟩, True.intro⟩, step176308⟩, step176309⟩, True.intro⟩, True.intro⟩, step176310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176311 : Forces 13 101 12 [1,5,0,10,2,0,0,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step176312 : Forces 13 101 12 [1,5,11,10,2,0,0,8,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step176313 : Forces 13 101 12 [1,5,0,10,2,11,0,8,9,0,4,3] [] Required := by
  refine priced 10006 [(313,p 0xc98a48c520b92730939441c834618830c2),(625,p 0xc98a48c520990730839439c834518828c2),(937,p 0xa52839ce)] ?_
  decide +kernel

theorem step354338 : Forces 13 101 14 [1,5,0,10,2,0,11,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354339 : Forces 13 101 14 [1,5,13,10,2,0,11,8,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step354340 : Forces 13 101 14 [1,5,0,10,2,13,11,8,9,0,4,3] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step354341 : Forces 13 101 14 [1,5,0,10,2,0,11,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step264260 : Forces 13 101 13 [1,5,0,10,2,0,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step354338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354339⟩, True.intro⟩, True.intro⟩, step354340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176314 : Forces 13 101 12 [1,5,0,10,2,0,11,8,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step264260
  decide +kernel

theorem step176315 : Forces 13 101 12 [1,5,0,10,2,0,0,8,9,11,4,3] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step109548 : Forces 13 101 11 [1,5,0,10,2,0,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step176311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176312⟩, True.intro⟩, True.intro⟩, step176313⟩, step176314⟩, True.intro⟩, True.intro⟩, step176315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176316 : Forces 13 101 12 [1,5,0,0,2,10,0,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step176317 : Forces 13 101 12 [1,5,11,0,2,10,0,8,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step176318 : Forces 13 101 12 [1,5,0,11,2,10,0,8,9,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step354342 : Forces 13 101 14 [1,5,0,0,2,10,11,8,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354343 : Forces 13 101 14 [1,5,13,0,2,10,11,8,9,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step354344 : Forces 13 101 14 [1,5,0,13,2,10,11,8,9,0,4,3] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step354345 : Forces 13 101 14 [1,5,0,0,2,10,11,8,9,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step264261 : Forces 13 101 13 [1,5,0,0,2,10,11,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step354342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354343⟩, step354344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176319 : Forces 13 101 12 [1,5,0,0,2,10,11,8,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264261
  decide +kernel

theorem step354346 : Forces 13 101 14 [1,5,0,0,2,10,0,8,9,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354347 : Forces 13 101 14 [1,5,13,0,2,10,0,8,9,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354348 : Forces 13 101 14 [1,5,0,13,2,10,0,8,9,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step406545 : Forces 13 101 15 [1,5,0,0,2,10,13,8,9,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step406546 : Forces 13 101 15 [1,5,14,0,2,10,13,8,9,11,4,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step450889 : Forces 13 101 20 [1,5,0,14,2,10,13,8,9,11,4,3] [19] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450890 : Forces 13 101 20 [1,5,19,14,2,10,13,8,9,11,4,3] [] Required := by
  refine collision 1 3 8 11 24 ?_
  decide +kernel

theorem step450516 : Forces 13 101 19 [1,5,0,14,2,10,13,8,9,11,4,3] [] Required := by
  refine splitGap ?_ step450889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449350 : Forces 13 101 18 [1,5,0,14,2,10,13,8,9,11,4,3] [] Required := by
  refine advance 9 12 ?_ step450516
  decide +kernel

theorem step444899 : Forces 13 101 17 [1,5,0,14,2,10,13,8,9,11,4,3] [] Required := by
  refine advance 7 9 ?_ step449350
  decide +kernel

theorem step433225 : Forces 13 101 16 [1,5,0,14,2,10,13,8,9,11,4,3] [] Required := by
  refine advance 3 5 ?_ step444899
  decide +kernel

theorem step406547 : Forces 13 101 15 [1,5,0,14,2,10,13,8,9,11,4,3] [] Required := by
  refine advance 9 11 ?_ step433225
  decide +kernel

theorem step354349 : Forces 13 101 14 [1,5,0,0,2,10,13,8,9,11,4,3] [] Required := by
  refine splitGap ?_ step406545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406546⟩, step406547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264262 : Forces 13 101 13 [1,5,0,0,2,10,0,8,9,11,4,3] [] Required := by
  refine splitGap ?_ step354346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354347⟩, step354348⟩, True.intro⟩, True.intro⟩, step354349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176320 : Forces 13 101 12 [1,5,0,0,2,10,0,8,9,11,4,3] [] Required := by
  refine advance 4 6 ?_ step264262
  decide +kernel

theorem step109549 : Forces 13 101 11 [1,5,0,0,2,10,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step176316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176317⟩, step176318⟩, True.intro⟩, True.intro⟩, step176319⟩, True.intro⟩, True.intro⟩, step176320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176321 : Forces 13 101 12 [1,5,0,0,2,0,10,8,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step176322 : Forces 13 101 12 [1,5,11,0,2,0,10,8,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step264263 : Forces 13 101 13 [1,5,0,11,2,0,10,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step264264 : Forces 13 101 13 [1,5,12,11,2,0,10,8,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step264265 : Forces 13 101 13 [1,5,0,11,2,12,10,8,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step264266 : Forces 13 101 13 [1,5,0,11,2,0,10,8,9,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step176323 : Forces 13 101 12 [1,5,0,11,2,0,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step264263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264264⟩, True.intro⟩, True.intro⟩, step264265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264267 : Forces 13 101 13 [1,5,0,0,2,11,10,8,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step264268 : Forces 13 101 13 [1,5,12,0,2,11,10,8,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step264269 : Forces 13 101 13 [1,5,0,12,2,11,10,8,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step264270 : Forces 13 101 13 [1,5,0,0,2,11,10,8,9,12,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176324 : Forces 13 101 12 [1,5,0,0,2,11,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step264267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264268⟩, step264269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176325 : Forces 13 101 12 [1,5,0,0,2,0,10,8,9,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step109550 : Forces 13 101 11 [1,5,0,0,2,0,10,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step176321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176322⟩, step176323⟩, True.intro⟩, step176324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109551 : Forces 13 101 11 [1,5,0,0,2,0,0,8,9,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step57367 : Forces 13 101 10 [1,5,0,0,2,0,0,8,9,0,4,3] [] Required := by
  refine splitGap ?_ step109546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109547⟩, step109548⟩, True.intro⟩, step109549⟩, step109550⟩, True.intro⟩, True.intro⟩, step109551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109552 : Forces 13 101 11 [1,5,0,0,2,0,0,8,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step109553 : Forces 13 101 11 [1,5,10,0,2,0,0,8,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step176326 : Forces 13 101 12 [1,5,0,10,2,0,0,8,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step176327 : Forces 13 101 12 [1,5,11,10,2,0,0,8,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step176328 : Forces 13 101 12 [1,5,0,10,2,11,0,8,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step406548 : Forces 13 101 15 [1,5,0,10,2,0,11,8,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step406549 : Forces 13 101 15 [1,5,14,10,2,0,11,8,0,9,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step406550 : Forces 13 101 15 [1,5,0,10,2,14,11,8,0,9,4,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step433226 : Forces 13 101 16 [1,5,0,10,2,0,11,8,14,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433227 : Forces 13 101 16 [1,5,15,10,2,0,11,8,14,9,4,3] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step433228 : Forces 13 101 16 [1,5,0,10,2,15,11,8,14,9,4,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step406551 : Forces 13 101 15 [1,5,0,10,2,0,11,8,14,9,4,3] [] Required := by
  refine splitGap ?_ step433226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433227⟩, True.intro⟩, True.intro⟩, step433228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354350 : Forces 13 101 14 [1,5,0,10,2,0,11,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step406548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406549⟩, True.intro⟩, True.intro⟩, step406550⟩, True.intro⟩, True.intro⟩, step406551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264271 : Forces 13 101 13 [1,5,0,10,2,0,11,8,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step354350
  decide +kernel

theorem step176329 : Forces 13 101 12 [1,5,0,10,2,0,11,8,0,9,4,3] [] Required := by
  refine advance 3 5 ?_ step264271
  decide +kernel

theorem step176330 : Forces 13 101 12 [1,5,0,10,2,0,0,8,11,9,4,3] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step109554 : Forces 13 101 11 [1,5,0,10,2,0,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step176326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176327⟩, True.intro⟩, True.intro⟩, step176328⟩, step176329⟩, True.intro⟩, step176330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176331 : Forces 13 101 12 [1,5,0,0,2,10,0,8,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step176332 : Forces 13 101 12 [1,5,11,0,2,10,0,8,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step176333 : Forces 13 101 12 [1,5,0,11,2,10,0,8,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step406552 : Forces 13 101 15 [1,5,0,0,2,10,11,8,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step406553 : Forces 13 101 15 [1,5,14,0,2,10,11,8,0,9,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step406554 : Forces 13 101 15 [1,5,0,14,2,10,11,8,0,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step406555 : Forces 13 101 15 [1,5,0,0,2,10,11,8,14,9,4,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step354351 : Forces 13 101 14 [1,5,0,0,2,10,11,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step406552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406553⟩, step406554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264272 : Forces 13 101 13 [1,5,0,0,2,10,11,8,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step354351
  decide +kernel

theorem step176334 : Forces 13 101 12 [1,5,0,0,2,10,11,8,0,9,4,3] [] Required := by
  refine advance 4 6 ?_ step264272
  decide +kernel

theorem step406556 : Forces 13 101 15 [1,5,0,0,2,10,0,8,11,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step406557 : Forces 13 101 15 [1,5,14,0,2,10,0,8,11,9,4,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step406558 : Forces 13 101 15 [1,5,0,14,2,10,0,8,11,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step406559 : Forces 13 101 15 [1,5,0,0,2,10,14,8,11,9,4,3] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step354352 : Forces 13 101 14 [1,5,0,0,2,10,0,8,11,9,4,3] [] Required := by
  refine splitGap ?_ step406556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406557⟩, step406558⟩, True.intro⟩, True.intro⟩, step406559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264273 : Forces 13 101 13 [1,5,0,0,2,10,0,8,11,9,4,3] [] Required := by
  refine advance 9 11 ?_ step354352
  decide +kernel

theorem step176335 : Forces 13 101 12 [1,5,0,0,2,10,0,8,11,9,4,3] [] Required := by
  refine advance 4 6 ?_ step264273
  decide +kernel

theorem step109555 : Forces 13 101 11 [1,5,0,0,2,10,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step176331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176332⟩, step176333⟩, True.intro⟩, True.intro⟩, step176334⟩, True.intro⟩, step176335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176336 : Forces 13 101 12 [1,5,0,0,2,0,10,8,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step176337 : Forces 13 101 12 [1,5,11,0,2,0,10,8,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step176338 : Forces 13 101 12 [1,5,0,11,2,0,10,8,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step176339 : Forces 13 101 12 [1,5,0,0,2,11,10,8,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step264274 : Forces 13 101 13 [1,5,0,0,2,0,10,8,11,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step264275 : Forces 13 101 13 [1,5,12,0,2,0,10,8,11,9,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step264276 : Forces 13 101 13 [1,5,0,12,2,0,10,8,11,9,4,3] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step264277 : Forces 13 101 13 [1,5,0,0,2,12,10,8,11,9,4,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step176340 : Forces 13 101 12 [1,5,0,0,2,0,10,8,11,9,4,3] [] Required := by
  refine splitGap ?_ step264274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264275⟩, step264276⟩, True.intro⟩, step264277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109556 : Forces 13 101 11 [1,5,0,0,2,0,10,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step176336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176337⟩, step176338⟩, True.intro⟩, step176339⟩, True.intro⟩, True.intro⟩, step176340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176341 : Forces 13 101 12 [1,5,0,0,2,0,0,8,10,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step176342 : Forces 13 101 12 [1,5,11,0,2,0,0,8,10,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step176343 : Forces 13 101 12 [1,5,0,11,2,0,0,8,10,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step176344 : Forces 13 101 12 [1,5,0,0,2,11,0,8,10,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176345 : Forces 13 101 12 [1,5,0,0,2,0,11,8,10,9,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step109557 : Forces 13 101 11 [1,5,0,0,2,0,0,8,10,9,4,3] [] Required := by
  refine splitGap ?_ step176341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176342⟩, step176343⟩, True.intro⟩, step176344⟩, step176345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57368 : Forces 13 101 10 [1,5,0,0,2,0,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step109552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109553⟩, step109554⟩, True.intro⟩, step109555⟩, step109556⟩, True.intro⟩, step109557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57369 : Forces 13 101 10 [1,5,0,0,2,0,0,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step109558 : Forces 13 101 11 [1,5,9,0,2,0,0,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step109559 : Forces 13 101 11 [1,5,9,10,2,0,0,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step176346 : Forces 13 101 12 [1,5,9,0,2,10,0,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step176347 : Forces 13 101 12 [1,5,9,11,2,10,0,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step354353 : Forces 13 101 14 [1,5,9,0,2,10,11,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354354 : Forces 13 101 14 [1,5,9,13,2,10,11,0,8,0,4,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step354355 : Forces 13 101 14 [1,5,9,0,2,10,11,13,8,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step354356 : Forces 13 101 14 [1,5,9,0,2,10,11,0,8,13,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step264278 : Forces 13 101 13 [1,5,9,0,2,10,11,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step354353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354355⟩, True.intro⟩, step354356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176348 : Forces 13 101 12 [1,5,9,0,2,10,11,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264278
  decide +kernel

theorem step354357 : Forces 13 101 14 [1,5,9,0,2,10,0,11,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354358 : Forces 13 101 14 [1,5,9,13,2,10,0,11,8,0,4,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step444900 : Forces 13 101 17 [1,5,9,0,2,10,13,11,8,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444901 : Forces 13 101 17 [1,5,9,16,2,10,13,11,8,0,4,3] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step444902 : Forces 13 101 17 [1,5,9,0,2,10,13,11,8,16,4,3] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step433229 : Forces 13 101 16 [1,5,9,0,2,10,13,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step444900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406560 : Forces 13 101 15 [1,5,9,0,2,10,13,11,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433229
  decide +kernel

theorem step354359 : Forces 13 101 14 [1,5,9,0,2,10,13,11,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406560
  decide +kernel

theorem step354360 : Forces 13 101 14 [1,5,9,0,2,10,0,11,8,13,4,3] [] Required := by
  refine priced 2 [(1,p 0x739c2908),(1,p 0x39ce)] ?_
  decide +kernel

theorem step264279 : Forces 13 101 13 [1,5,9,0,2,10,0,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step354357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354358⟩, True.intro⟩, True.intro⟩, step354359⟩, True.intro⟩, True.intro⟩, step354360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176349 : Forces 13 101 12 [1,5,9,0,2,10,0,11,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264279
  decide +kernel

theorem step176350 : Forces 13 101 12 [1,5,9,0,2,10,0,0,8,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109560 : Forces 13 101 11 [1,5,9,0,2,10,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step176346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176347⟩, True.intro⟩, True.intro⟩, step176348⟩, step176349⟩, True.intro⟩, step176350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176351 : Forces 13 101 12 [1,5,9,0,2,0,10,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176352 : Forces 13 101 12 [1,5,9,11,2,0,10,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step264280 : Forces 13 101 13 [1,5,9,0,2,11,10,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step264281 : Forces 13 101 13 [1,5,9,12,2,11,10,0,8,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step444903 : Forces 13 101 17 [1,5,9,0,2,11,10,12,8,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444904 : Forces 13 101 17 [1,5,9,16,2,11,10,12,8,0,4,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step444905 : Forces 13 101 17 [1,5,9,0,2,11,10,12,8,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433230 : Forces 13 101 16 [1,5,9,0,2,11,10,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step444903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406561 : Forces 13 101 15 [1,5,9,0,2,11,10,12,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433230
  decide +kernel

theorem step354361 : Forces 13 101 14 [1,5,9,0,2,11,10,12,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406561
  decide +kernel

theorem step264282 : Forces 13 101 13 [1,5,9,0,2,11,10,12,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354361
  decide +kernel

theorem step264283 : Forces 13 101 13 [1,5,9,0,2,11,10,0,8,12,4,3] [] Required := by
  refine priced 9999 [(476,p 0x4c841c68a41852082902),(2857,p 0x4c841c2908)] ?_
  decide +kernel

theorem step176353 : Forces 13 101 12 [1,5,9,0,2,11,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step264280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264282⟩, True.intro⟩, step264283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264284 : Forces 13 101 13 [1,5,9,0,2,0,10,11,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264285 : Forces 13 101 13 [1,5,9,12,2,0,10,11,8,0,4,3] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step264286 : Forces 13 101 13 [1,5,9,0,2,12,10,11,8,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264287 : Forces 13 101 13 [1,5,9,0,2,0,10,11,8,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176354 : Forces 13 101 12 [1,5,9,0,2,0,10,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step264284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264285⟩, True.intro⟩, step264286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176355 : Forces 13 101 12 [1,5,9,0,2,0,10,0,8,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109561 : Forces 13 101 11 [1,5,9,0,2,0,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step176351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176352⟩, True.intro⟩, step176353⟩, True.intro⟩, step176354⟩, True.intro⟩, step176355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176356 : Forces 13 101 12 [1,5,9,0,2,0,0,10,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step176357 : Forces 13 101 12 [1,5,9,11,2,0,0,10,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step264288 : Forces 13 101 13 [1,5,9,0,2,11,0,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step264289 : Forces 13 101 13 [1,5,9,12,2,11,0,10,8,0,4,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step444906 : Forces 13 101 17 [1,5,9,0,2,11,12,10,8,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444907 : Forces 13 101 17 [1,5,9,16,2,11,12,10,8,0,4,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step444908 : Forces 13 101 17 [1,5,9,0,2,11,12,10,8,16,4,3] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step433231 : Forces 13 101 16 [1,5,9,0,2,11,12,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step444906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406562 : Forces 13 101 15 [1,5,9,0,2,11,12,10,8,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433231
  decide +kernel

theorem step354362 : Forces 13 101 14 [1,5,9,0,2,11,12,10,8,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406562
  decide +kernel

theorem step264290 : Forces 13 101 13 [1,5,9,0,2,11,12,10,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354362
  decide +kernel

theorem step264291 : Forces 13 101 13 [1,5,9,0,2,11,0,10,8,12,4,3] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step176358 : Forces 13 101 12 [1,5,9,0,2,11,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step264288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264289⟩, True.intro⟩, True.intro⟩, step264290⟩, True.intro⟩, True.intro⟩, step264291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264292 : Forces 13 101 13 [1,5,9,0,2,0,11,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264293 : Forces 13 101 13 [1,5,9,12,2,0,11,10,8,0,4,3] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step264294 : Forces 13 101 13 [1,5,9,0,2,12,11,10,8,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264295 : Forces 13 101 13 [1,5,9,0,2,0,11,10,8,12,4,3] [] Required := by
  refine priced 2 [(1,p 0x3463142908)] ?_
  decide +kernel

theorem step176359 : Forces 13 101 12 [1,5,9,0,2,0,11,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step264292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264293⟩, True.intro⟩, step264294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176360 : Forces 13 101 12 [1,5,9,0,2,0,0,10,8,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step109562 : Forces 13 101 11 [1,5,9,0,2,0,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step176356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176357⟩, True.intro⟩, step176358⟩, step176359⟩, True.intro⟩, True.intro⟩, step176360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109563 : Forces 13 101 11 [1,5,9,0,2,0,0,0,8,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step57370 : Forces 13 101 10 [1,5,9,0,2,0,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step109558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109559⟩, True.intro⟩, step109560⟩, step109561⟩, step109562⟩, True.intro⟩, step109563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109564 : Forces 13 101 11 [1,5,0,9,2,0,0,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step109565 : Forces 13 101 11 [1,5,10,9,2,0,0,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step109566 : Forces 13 101 11 [1,5,0,9,2,10,0,0,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1931492e990730839439c834518828c2),(2,p 0x294a2239ce)] ?_
  decide +kernel

theorem step264296 : Forces 13 101 13 [1,5,0,9,2,0,10,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step264297 : Forces 13 101 13 [1,5,12,9,2,0,10,0,8,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step354363 : Forces 13 101 14 [1,5,0,9,2,12,10,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354364 : Forces 13 101 14 [1,5,13,9,2,12,10,0,8,0,4,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step354365 : Forces 13 101 14 [1,5,0,9,2,12,10,13,8,0,4,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step433232 : Forces 13 101 16 [1,5,0,9,2,12,10,0,8,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step433233 : Forces 13 101 16 [1,5,15,9,2,12,10,0,8,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433234 : Forces 13 101 16 [1,5,0,9,2,12,10,15,8,13,4,3] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step406563 : Forces 13 101 15 [1,5,0,9,2,12,10,0,8,13,4,3] [] Required := by
  refine splitGap ?_ step433232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354366 : Forces 13 101 14 [1,5,0,9,2,12,10,0,8,13,4,3] [] Required := by
  refine advance 4 6 ?_ step406563
  decide +kernel

theorem step264298 : Forces 13 101 13 [1,5,0,9,2,12,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step354363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354365⟩, True.intro⟩, step354366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354367 : Forces 13 101 14 [1,5,0,9,2,0,10,12,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354368 : Forces 13 101 14 [1,5,13,9,2,0,10,12,8,0,4,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step406564 : Forces 13 101 15 [1,5,0,9,2,13,10,12,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406565 : Forces 13 101 15 [1,5,14,9,2,13,10,12,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406566 : Forces 13 101 15 [1,5,0,9,2,13,10,12,8,14,4,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step354369 : Forces 13 101 14 [1,5,0,9,2,13,10,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step406564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354370 : Forces 13 101 14 [1,5,0,9,2,0,10,12,8,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264299 : Forces 13 101 13 [1,5,0,9,2,0,10,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step354367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354368⟩, True.intro⟩, True.intro⟩, step354369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354371 : Forces 13 101 14 [1,5,0,9,2,0,10,0,8,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step354372 : Forces 13 101 14 [1,5,13,9,2,0,10,0,8,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step354373 : Forces 13 101 14 [1,5,0,9,2,13,10,0,8,12,4,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step406567 : Forces 13 101 15 [1,5,0,9,2,0,10,13,8,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406568 : Forces 13 101 15 [1,5,14,9,2,0,10,13,8,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406569 : Forces 13 101 15 [1,5,0,9,2,14,10,13,8,12,4,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step354374 : Forces 13 101 14 [1,5,0,9,2,0,10,13,8,12,4,3] [] Required := by
  refine splitGap ?_ step406567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406568⟩, True.intro⟩, True.intro⟩, step406569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264300 : Forces 13 101 13 [1,5,0,9,2,0,10,0,8,12,4,3] [] Required := by
  refine splitGap ?_ step354371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354372⟩, True.intro⟩, True.intro⟩, step354373⟩, True.intro⟩, step354374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176361 : Forces 13 101 12 [1,5,0,9,2,0,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step264296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264297⟩, True.intro⟩, True.intro⟩, step264298⟩, True.intro⟩, step264299⟩, True.intro⟩, step264300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109567 : Forces 13 101 11 [1,5,0,9,2,0,10,0,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step176361
  decide +kernel

theorem step264301 : Forces 13 101 13 [1,5,0,9,2,0,0,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step264302 : Forces 13 101 13 [1,5,12,9,2,0,0,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step264303 : Forces 13 101 13 [1,5,0,9,2,12,0,10,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520990730839439c834518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step354375 : Forces 13 101 14 [1,5,0,9,2,0,12,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354376 : Forces 13 101 14 [1,5,13,9,2,0,12,10,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step406570 : Forces 13 101 15 [1,5,0,9,2,13,12,10,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406571 : Forces 13 101 15 [1,5,14,9,2,13,12,10,8,0,4,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step406572 : Forces 13 101 15 [1,5,0,9,2,13,12,10,8,14,4,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step354377 : Forces 13 101 14 [1,5,0,9,2,13,12,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step406570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354378 : Forces 13 101 14 [1,5,0,9,2,0,12,10,8,13,4,3] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step264304 : Forces 13 101 13 [1,5,0,9,2,0,12,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step354375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354376⟩, True.intro⟩, True.intro⟩, step354377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264305 : Forces 13 101 13 [1,5,0,9,2,0,0,10,8,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step176362 : Forces 13 101 12 [1,5,0,9,2,0,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step264301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264302⟩, True.intro⟩, True.intro⟩, step264303⟩, step264304⟩, True.intro⟩, True.intro⟩, step264305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109568 : Forces 13 101 11 [1,5,0,9,2,0,0,10,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step176362
  decide +kernel

theorem step109569 : Forces 13 101 11 [1,5,0,9,2,0,0,0,8,10,4,3] [] Required := by
  refine priced 11 [(1,p 0x5d344731439882c518828c2),(2,p 0x44f34631418c6),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step57371 : Forces 13 101 10 [1,5,0,9,2,0,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step109564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109565⟩, True.intro⟩, True.intro⟩, step109566⟩, step109567⟩, step109568⟩, True.intro⟩, step109569⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
