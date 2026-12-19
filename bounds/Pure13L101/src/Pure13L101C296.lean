import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step109522 : Forces 13 101 11 [1,5,9,0,2,0,0,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step109523 : Forces 13 101 11 [1,5,9,10,2,0,0,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step176266 : Forces 13 101 12 [1,5,9,0,2,10,0,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step176267 : Forces 13 101 12 [1,5,9,11,2,10,0,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step354261 : Forces 13 101 14 [1,5,9,0,2,10,11,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step354262 : Forces 13 101 14 [1,5,9,13,2,10,11,8,0,0,4,3] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step354263 : Forces 13 101 14 [1,5,9,0,2,10,11,8,13,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step354264 : Forces 13 101 14 [1,5,9,0,2,10,11,8,0,13,4,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step264190 : Forces 13 101 13 [1,5,9,0,2,10,11,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step354261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354263⟩, step354264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176268 : Forces 13 101 12 [1,5,9,0,2,10,11,8,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264190
  decide +kernel

theorem step354265 : Forces 13 101 14 [1,5,9,0,2,10,0,8,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354266 : Forces 13 101 14 [1,5,9,13,2,10,0,8,11,0,4,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step444890 : Forces 13 101 17 [1,5,9,0,2,10,13,8,11,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444891 : Forces 13 101 17 [1,5,9,16,2,10,13,8,11,0,4,3] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step444892 : Forces 13 101 17 [1,5,9,0,2,10,13,8,11,16,4,3] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step433213 : Forces 13 101 16 [1,5,9,0,2,10,13,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step444890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406521 : Forces 13 101 15 [1,5,9,0,2,10,13,8,11,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433213
  decide +kernel

theorem step354267 : Forces 13 101 14 [1,5,9,0,2,10,13,8,11,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406521
  decide +kernel

theorem step354268 : Forces 13 101 14 [1,5,9,0,2,10,0,8,11,13,4,3] [] Required := by
  refine priced 2 [(1,p 0x739c2908),(1,p 0x39ce)] ?_
  decide +kernel

theorem step264191 : Forces 13 101 13 [1,5,9,0,2,10,0,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step354265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354266⟩, True.intro⟩, True.intro⟩, step354267⟩, True.intro⟩, True.intro⟩, step354268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176269 : Forces 13 101 12 [1,5,9,0,2,10,0,8,11,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264191
  decide +kernel

theorem step176270 : Forces 13 101 12 [1,5,9,0,2,10,0,8,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109524 : Forces 13 101 11 [1,5,9,0,2,10,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step176266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176267⟩, True.intro⟩, True.intro⟩, step176268⟩, True.intro⟩, step176269⟩, step176270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176271 : Forces 13 101 12 [1,5,9,0,2,0,10,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176272 : Forces 13 101 12 [1,5,9,11,2,0,10,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step264192 : Forces 13 101 13 [1,5,9,0,2,11,10,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step264193 : Forces 13 101 13 [1,5,9,12,2,11,10,8,0,0,4,3] [] Required := by
  refine collision 0 5 5 8 29 ?_
  decide +kernel

theorem step444893 : Forces 13 101 17 [1,5,9,0,2,11,10,8,12,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444894 : Forces 13 101 17 [1,5,9,16,2,11,10,8,12,0,4,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step444895 : Forces 13 101 17 [1,5,9,0,2,11,10,8,12,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433214 : Forces 13 101 16 [1,5,9,0,2,11,10,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step444893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406522 : Forces 13 101 15 [1,5,9,0,2,11,10,8,12,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433214
  decide +kernel

theorem step354269 : Forces 13 101 14 [1,5,9,0,2,11,10,8,12,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406522
  decide +kernel

theorem step264194 : Forces 13 101 13 [1,5,9,0,2,11,10,8,12,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354269
  decide +kernel

theorem step264195 : Forces 13 101 13 [1,5,9,0,2,11,10,8,0,12,4,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step176273 : Forces 13 101 12 [1,5,9,0,2,11,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step264192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264194⟩, step264195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264196 : Forces 13 101 13 [1,5,9,0,2,0,10,8,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264197 : Forces 13 101 13 [1,5,9,12,2,0,10,8,11,0,4,3] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step264198 : Forces 13 101 13 [1,5,9,0,2,12,10,8,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264199 : Forces 13 101 13 [1,5,9,0,2,0,10,8,11,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176274 : Forces 13 101 12 [1,5,9,0,2,0,10,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step264196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264197⟩, True.intro⟩, step264198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176275 : Forces 13 101 12 [1,5,9,0,2,0,10,8,0,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step109525 : Forces 13 101 11 [1,5,9,0,2,0,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step176271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176272⟩, True.intro⟩, step176273⟩, True.intro⟩, True.intro⟩, step176274⟩, step176275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176276 : Forces 13 101 12 [1,5,9,0,2,0,0,8,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step176277 : Forces 13 101 12 [1,5,9,11,2,0,0,8,10,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step264200 : Forces 13 101 13 [1,5,9,0,2,11,0,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step264201 : Forces 13 101 13 [1,5,9,12,2,11,0,8,10,0,4,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step444896 : Forces 13 101 17 [1,5,9,0,2,11,12,8,10,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444897 : Forces 13 101 17 [1,5,9,16,2,11,12,8,10,0,4,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step444898 : Forces 13 101 17 [1,5,9,0,2,11,12,8,10,16,4,3] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step433215 : Forces 13 101 16 [1,5,9,0,2,11,12,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step444896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406523 : Forces 13 101 15 [1,5,9,0,2,11,12,8,10,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433215
  decide +kernel

theorem step354270 : Forces 13 101 14 [1,5,9,0,2,11,12,8,10,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406523
  decide +kernel

theorem step264202 : Forces 13 101 13 [1,5,9,0,2,11,12,8,10,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354270
  decide +kernel

theorem step264203 : Forces 13 101 13 [1,5,9,0,2,11,0,8,10,12,4,3] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step176278 : Forces 13 101 12 [1,5,9,0,2,11,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step264200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264201⟩, True.intro⟩, True.intro⟩, step264202⟩, True.intro⟩, True.intro⟩, step264203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264204 : Forces 13 101 13 [1,5,9,0,2,0,11,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264205 : Forces 13 101 13 [1,5,9,12,2,0,11,8,10,0,4,3] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step264206 : Forces 13 101 13 [1,5,9,0,2,12,11,8,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264207 : Forces 13 101 13 [1,5,9,0,2,0,11,8,10,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176279 : Forces 13 101 12 [1,5,9,0,2,0,11,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step264204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264205⟩, True.intro⟩, step264206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176280 : Forces 13 101 12 [1,5,9,0,2,0,0,8,10,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step109526 : Forces 13 101 11 [1,5,9,0,2,0,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step176276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176277⟩, True.intro⟩, step176278⟩, step176279⟩, True.intro⟩, True.intro⟩, step176280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109527 : Forces 13 101 11 [1,5,9,0,2,0,0,8,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step57363 : Forces 13 101 10 [1,5,9,0,2,0,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step109522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109523⟩, True.intro⟩, step109524⟩, step109525⟩, True.intro⟩, step109526⟩, step109527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109528 : Forces 13 101 11 [1,5,0,9,2,0,0,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step109529 : Forces 13 101 11 [1,5,10,9,2,0,0,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step109530 : Forces 13 101 11 [1,5,0,9,2,10,0,8,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step264208 : Forces 13 101 13 [1,5,0,9,2,0,10,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step264209 : Forces 13 101 13 [1,5,12,9,2,0,10,8,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step354271 : Forces 13 101 14 [1,5,0,9,2,12,10,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step354272 : Forces 13 101 14 [1,5,13,9,2,12,10,8,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step354273 : Forces 13 101 14 [1,5,0,9,2,12,10,8,13,0,4,3] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520528e34618828c2),(323,p 0x64c52452902c518828c2),(1290,p 0x5294)] ?_
  decide +kernel

theorem step433216 : Forces 13 101 16 [1,5,0,9,2,12,10,8,0,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433217 : Forces 13 101 16 [1,5,15,9,2,12,10,8,0,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433218 : Forces 13 101 16 [1,5,0,9,2,12,10,8,15,13,4,3] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step406524 : Forces 13 101 15 [1,5,0,9,2,12,10,8,0,13,4,3] [] Required := by
  refine splitGap ?_ step433216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354274 : Forces 13 101 14 [1,5,0,9,2,12,10,8,0,13,4,3] [] Required := by
  refine advance 4 6 ?_ step406524
  decide +kernel

theorem step264210 : Forces 13 101 13 [1,5,0,9,2,12,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step354271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354273⟩, step354274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354275 : Forces 13 101 14 [1,5,0,9,2,0,10,8,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354276 : Forces 13 101 14 [1,5,13,9,2,0,10,8,12,0,4,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step354277 : Forces 13 101 14 [1,5,0,9,2,13,10,8,12,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step354278 : Forces 13 101 14 [1,5,0,9,2,0,10,8,12,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264211 : Forces 13 101 13 [1,5,0,9,2,0,10,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step354275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354276⟩, True.intro⟩, True.intro⟩, step354277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354279 : Forces 13 101 14 [1,5,0,9,2,0,10,8,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step354280 : Forces 13 101 14 [1,5,13,9,2,0,10,8,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step406525 : Forces 13 101 15 [1,5,0,9,2,13,10,8,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step406526 : Forces 13 101 15 [1,5,14,9,2,13,10,8,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406527 : Forces 13 101 15 [1,5,0,9,2,13,10,8,14,12,4,3] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step354281 : Forces 13 101 14 [1,5,0,9,2,13,10,8,0,12,4,3] [] Required := by
  refine splitGap ?_ step406525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406528 : Forces 13 101 15 [1,5,0,9,2,0,10,8,13,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406529 : Forces 13 101 15 [1,5,14,9,2,0,10,8,13,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406530 : Forces 13 101 15 [1,5,0,9,2,14,10,8,13,12,4,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step354282 : Forces 13 101 14 [1,5,0,9,2,0,10,8,13,12,4,3] [] Required := by
  refine splitGap ?_ step406528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406529⟩, True.intro⟩, True.intro⟩, step406530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264212 : Forces 13 101 13 [1,5,0,9,2,0,10,8,0,12,4,3] [] Required := by
  refine splitGap ?_ step354279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354280⟩, True.intro⟩, True.intro⟩, step354281⟩, True.intro⟩, True.intro⟩, step354282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176281 : Forces 13 101 12 [1,5,0,9,2,0,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step264208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264209⟩, True.intro⟩, True.intro⟩, step264210⟩, True.intro⟩, True.intro⟩, step264211⟩, step264212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109531 : Forces 13 101 11 [1,5,0,9,2,0,10,8,0,0,4,3] [] Required := by
  refine advance 3 5 ?_ step176281
  decide +kernel

theorem step109532 : Forces 13 101 11 [1,5,0,9,2,0,0,8,10,0,4,3] [] Required := by
  refine priced 28 [(1,p 0x19314918a4154c9314418834518828c2),(2,p 0x19314918a41344831439882c518828c2)] ?_
  decide +kernel

theorem step109533 : Forces 13 101 11 [1,5,0,9,2,0,0,8,0,10,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98941344831439882c518828c2),(1,p 0x12948f34631418c6),(1,p 0x39ce)] ?_
  decide +kernel

theorem step57364 : Forces 13 101 10 [1,5,0,9,2,0,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step109528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109529⟩, True.intro⟩, True.intro⟩, step109530⟩, step109531⟩, True.intro⟩, step109532⟩, step109533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109534 : Forces 13 101 11 [1,5,0,0,2,9,0,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264213 : Forces 13 101 13 [1,5,10,0,2,9,0,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step264214 : Forces 13 101 13 [1,5,10,12,2,9,0,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step354283 : Forces 13 101 14 [1,5,10,0,2,9,12,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step354284 : Forces 13 101 14 [1,5,10,13,2,9,12,8,0,0,4,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step354285 : Forces 13 101 14 [1,5,10,0,2,9,12,8,13,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step354286 : Forces 13 101 14 [1,5,10,0,2,9,12,8,0,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264215 : Forces 13 101 13 [1,5,10,0,2,9,12,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step354283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354285⟩, step354286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354287 : Forces 13 101 14 [1,5,10,0,2,9,0,8,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354288 : Forces 13 101 14 [1,5,10,13,2,9,0,8,12,0,4,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step406531 : Forces 13 101 15 [1,5,10,0,2,9,13,8,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406532 : Forces 13 101 15 [1,5,10,14,2,9,13,8,12,0,4,3] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step406533 : Forces 13 101 15 [1,5,10,0,2,9,13,8,12,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step354289 : Forces 13 101 14 [1,5,10,0,2,9,13,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step406531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354290 : Forces 13 101 14 [1,5,10,0,2,9,0,8,12,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264216 : Forces 13 101 13 [1,5,10,0,2,9,0,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step354287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354288⟩, True.intro⟩, True.intro⟩, step354289⟩, True.intro⟩, True.intro⟩, step354290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264217 : Forces 13 101 13 [1,5,10,0,2,9,0,8,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176282 : Forces 13 101 12 [1,5,10,0,2,9,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step264213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264214⟩, True.intro⟩, True.intro⟩, step264215⟩, True.intro⟩, step264216⟩, step264217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109535 : Forces 13 101 11 [1,5,10,0,2,9,0,8,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step176282
  decide +kernel

theorem step109536 : Forces 13 101 11 [1,5,0,10,2,9,0,8,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step264218 : Forces 13 101 13 [1,5,0,0,2,9,10,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step264219 : Forces 13 101 13 [1,5,12,0,2,9,10,8,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step354291 : Forces 13 101 14 [1,5,0,12,2,9,10,8,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step354292 : Forces 13 101 14 [1,5,13,12,2,9,10,8,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step354293 : Forces 13 101 14 [1,5,0,12,2,9,10,8,13,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step433219 : Forces 13 101 16 [1,5,0,12,2,9,10,8,0,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433220 : Forces 13 101 16 [1,5,15,12,2,9,10,8,0,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433221 : Forces 13 101 16 [1,5,0,12,2,9,10,8,15,13,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step406534 : Forces 13 101 15 [1,5,0,12,2,9,10,8,0,13,4,3] [] Required := by
  refine splitGap ?_ step433219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354294 : Forces 13 101 14 [1,5,0,12,2,9,10,8,0,13,4,3] [] Required := by
  refine advance 3 5 ?_ step406534
  decide +kernel

theorem step264220 : Forces 13 101 13 [1,5,0,12,2,9,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step354291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354293⟩, step354294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354295 : Forces 13 101 14 [1,5,0,0,2,9,10,8,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354296 : Forces 13 101 14 [1,5,13,0,2,9,10,8,12,0,4,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step354297 : Forces 13 101 14 [1,5,0,13,2,9,10,8,12,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step354298 : Forces 13 101 14 [1,5,0,0,2,9,10,8,12,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264221 : Forces 13 101 13 [1,5,0,0,2,9,10,8,12,0,4,3] [] Required := by
  refine splitGap ?_ step354295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354296⟩, step354297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264222 : Forces 13 101 13 [1,5,0,0,2,9,10,8,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176283 : Forces 13 101 12 [1,5,0,0,2,9,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step264218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264219⟩, step264220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264221⟩, step264222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109537 : Forces 13 101 11 [1,5,0,0,2,9,10,8,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step176283
  decide +kernel

theorem step264223 : Forces 13 101 13 [1,5,0,0,2,9,0,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step264224 : Forces 13 101 13 [1,5,12,0,2,9,0,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step354299 : Forces 13 101 14 [1,5,0,12,2,9,0,8,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354300 : Forces 13 101 14 [1,5,13,12,2,9,0,8,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354301 : Forces 13 101 14 [1,5,0,12,2,9,13,8,10,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step354302 : Forces 13 101 14 [1,5,0,12,2,9,0,8,10,13,4,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step264225 : Forces 13 101 13 [1,5,0,12,2,9,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step354299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354301⟩, True.intro⟩, True.intro⟩, step354302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354303 : Forces 13 101 14 [1,5,0,0,2,9,12,8,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354304 : Forces 13 101 14 [1,5,13,0,2,9,12,8,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354305 : Forces 13 101 14 [1,5,0,13,2,9,12,8,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step354306 : Forces 13 101 14 [1,5,0,0,2,9,12,8,10,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264226 : Forces 13 101 13 [1,5,0,0,2,9,12,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step354303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354304⟩, step354305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354307 : Forces 13 101 14 [1,5,0,0,2,9,0,8,10,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354308 : Forces 13 101 14 [1,5,13,0,2,9,0,8,10,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step406535 : Forces 13 101 15 [1,5,0,13,2,9,0,8,10,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406536 : Forces 13 101 15 [1,5,14,13,2,9,0,8,10,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406537 : Forces 13 101 15 [1,5,0,13,2,9,14,8,10,12,4,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step354309 : Forces 13 101 14 [1,5,0,13,2,9,0,8,10,12,4,3] [] Required := by
  refine splitGap ?_ step406535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354310 : Forces 13 101 14 [1,5,0,0,2,9,13,8,10,12,4,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step264227 : Forces 13 101 13 [1,5,0,0,2,9,0,8,10,12,4,3] [] Required := by
  refine splitGap ?_ step354307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354308⟩, step354309⟩, True.intro⟩, True.intro⟩, step354310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176284 : Forces 13 101 12 [1,5,0,0,2,9,0,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step264223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264224⟩, step264225⟩, True.intro⟩, True.intro⟩, step264226⟩, True.intro⟩, True.intro⟩, step264227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109538 : Forces 13 101 11 [1,5,0,0,2,9,0,8,10,0,4,3] [] Required := by
  refine advance 4 6 ?_ step176284
  decide +kernel

theorem step264228 : Forces 13 101 13 [1,5,0,0,2,9,0,8,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264229 : Forces 13 101 13 [1,5,12,0,2,9,0,8,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step264230 : Forces 13 101 13 [1,5,0,12,2,9,0,8,0,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step354311 : Forces 13 101 14 [1,5,0,0,2,9,12,8,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step354312 : Forces 13 101 14 [1,5,13,0,2,9,12,8,0,10,4,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step354313 : Forces 13 101 14 [1,5,0,13,2,9,12,8,0,10,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step354314 : Forces 13 101 14 [1,5,0,0,2,9,12,8,13,10,4,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step264231 : Forces 13 101 13 [1,5,0,0,2,9,12,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step354311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354312⟩, step354313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354315 : Forces 13 101 14 [1,5,0,0,2,9,0,8,12,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step433222 : Forces 13 101 16 [1,5,13,0,2,9,0,8,12,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step433223 : Forces 13 101 16 [1,5,13,15,2,9,0,8,12,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step433224 : Forces 13 101 16 [1,5,13,0,2,9,15,8,12,10,4,3] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step406538 : Forces 13 101 15 [1,5,13,0,2,9,0,8,12,10,4,3] [] Required := by
  refine splitGap ?_ step433222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433223⟩, True.intro⟩, True.intro⟩, step433224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354316 : Forces 13 101 14 [1,5,13,0,2,9,0,8,12,10,4,3] [] Required := by
  refine advance 9 11 ?_ step406538
  decide +kernel

theorem step354317 : Forces 13 101 14 [1,5,0,13,2,9,0,8,12,10,4,3] [] Required := by
  refine priced 1 [(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step354318 : Forces 13 101 14 [1,5,0,0,2,9,13,8,12,10,4,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step264232 : Forces 13 101 13 [1,5,0,0,2,9,0,8,12,10,4,3] [] Required := by
  refine splitGap ?_ step354315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354316⟩, step354317⟩, True.intro⟩, True.intro⟩, step354318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176285 : Forces 13 101 12 [1,5,0,0,2,9,0,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step264228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264229⟩, step264230⟩, True.intro⟩, True.intro⟩, step264231⟩, True.intro⟩, step264232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109539 : Forces 13 101 11 [1,5,0,0,2,9,0,8,0,10,4,3] [] Required := by
  refine advance 4 6 ?_ step176285
  decide +kernel

theorem step57365 : Forces 13 101 10 [1,5,0,0,2,9,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step109534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109535⟩, step109536⟩, True.intro⟩, True.intro⟩, step109537⟩, True.intro⟩, step109538⟩, step109539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109540 : Forces 13 101 11 [1,5,0,0,2,0,9,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step176286 : Forces 13 101 12 [1,5,10,0,2,0,9,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176287 : Forces 13 101 12 [1,5,10,11,2,0,9,8,0,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step264233 : Forces 13 101 13 [1,5,10,0,2,11,9,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step264234 : Forces 13 101 13 [1,5,10,12,2,11,9,8,0,0,4,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step264235 : Forces 13 101 13 [1,5,10,0,2,11,9,8,12,0,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step264236 : Forces 13 101 13 [1,5,10,0,2,11,9,8,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176288 : Forces 13 101 12 [1,5,10,0,2,11,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step264233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264235⟩, step264236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264237 : Forces 13 101 13 [1,5,10,0,2,0,9,8,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264238 : Forces 13 101 13 [1,5,10,12,2,0,9,8,11,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step354319 : Forces 13 101 14 [1,5,10,0,2,12,9,8,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step354320 : Forces 13 101 14 [1,5,10,13,2,12,9,8,11,0,4,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step354321 : Forces 13 101 14 [1,5,10,0,2,12,9,8,11,13,4,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step264239 : Forces 13 101 13 [1,5,10,0,2,12,9,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step354319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264240 : Forces 13 101 13 [1,5,10,0,2,0,9,8,11,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176289 : Forces 13 101 12 [1,5,10,0,2,0,9,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step264237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264238⟩, True.intro⟩, step264239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176290 : Forces 13 101 12 [1,5,10,0,2,0,9,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109541 : Forces 13 101 11 [1,5,10,0,2,0,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step176286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176287⟩, True.intro⟩, step176288⟩, True.intro⟩, True.intro⟩, step176289⟩, step176290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176291 : Forces 13 101 12 [1,5,0,10,2,0,9,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step176292 : Forces 13 101 12 [1,5,11,10,2,0,9,8,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step176293 : Forces 13 101 12 [1,5,0,10,2,11,9,8,0,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step354322 : Forces 13 101 14 [1,5,0,10,2,0,9,8,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354323 : Forces 13 101 14 [1,5,13,10,2,0,9,8,11,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step354324 : Forces 13 101 14 [1,5,0,10,2,13,9,8,11,0,4,3] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step354325 : Forces 13 101 14 [1,5,0,10,2,0,9,8,11,13,4,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step264241 : Forces 13 101 13 [1,5,0,10,2,0,9,8,11,0,4,3] [] Required := by
  refine splitGap ?_ step354322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354323⟩, True.intro⟩, True.intro⟩, step354324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176294 : Forces 13 101 12 [1,5,0,10,2,0,9,8,11,0,4,3] [] Required := by
  refine advance 3 5 ?_ step264241
  decide +kernel

theorem step354326 : Forces 13 101 14 [1,5,0,10,2,0,9,8,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step354327 : Forces 13 101 14 [1,5,13,10,2,0,9,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354328 : Forces 13 101 14 [1,5,0,10,2,13,9,8,0,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step406539 : Forces 13 101 15 [1,5,0,10,2,0,9,8,13,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406540 : Forces 13 101 15 [1,5,14,10,2,0,9,8,13,11,4,3] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step406541 : Forces 13 101 15 [1,5,0,10,2,14,9,8,13,11,4,3] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step354329 : Forces 13 101 14 [1,5,0,10,2,0,9,8,13,11,4,3] [] Required := by
  refine splitGap ?_ step406539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406540⟩, True.intro⟩, True.intro⟩, step406541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264242 : Forces 13 101 13 [1,5,0,10,2,0,9,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step354326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354327⟩, True.intro⟩, True.intro⟩, step354328⟩, True.intro⟩, True.intro⟩, step354329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176295 : Forces 13 101 12 [1,5,0,10,2,0,9,8,0,11,4,3] [] Required := by
  refine advance 3 5 ?_ step264242
  decide +kernel

theorem step109542 : Forces 13 101 11 [1,5,0,10,2,0,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step176291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176292⟩, True.intro⟩, True.intro⟩, step176293⟩, True.intro⟩, True.intro⟩, step176294⟩, step176295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176296 : Forces 13 101 12 [1,5,0,0,2,10,9,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step176297 : Forces 13 101 12 [1,5,11,0,2,10,9,8,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step176298 : Forces 13 101 12 [1,5,0,11,2,10,9,8,0,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step176299 : Forces 13 101 12 [1,5,0,0,2,10,9,8,11,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step354330 : Forces 13 101 14 [1,5,0,0,2,10,9,8,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step354331 : Forces 13 101 14 [1,5,13,0,2,10,9,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354332 : Forces 13 101 14 [1,5,0,13,2,10,9,8,0,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step354333 : Forces 13 101 14 [1,5,0,0,2,10,9,8,13,11,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step264243 : Forces 13 101 13 [1,5,0,0,2,10,9,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step354330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354331⟩, step354332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176300 : Forces 13 101 12 [1,5,0,0,2,10,9,8,0,11,4,3] [] Required := by
  refine advance 4 6 ?_ step264243
  decide +kernel

theorem step109543 : Forces 13 101 11 [1,5,0,0,2,10,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step176296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176297⟩, step176298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176299⟩, step176300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176301 : Forces 13 101 12 [1,5,0,0,2,0,9,8,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step176302 : Forces 13 101 12 [1,5,11,0,2,0,9,8,10,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step264244 : Forces 13 101 13 [1,5,0,11,2,0,9,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step264245 : Forces 13 101 13 [1,5,12,11,2,0,9,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step264246 : Forces 13 101 13 [1,5,0,11,2,12,9,8,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step264247 : Forces 13 101 13 [1,5,0,11,2,0,9,8,10,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step176303 : Forces 13 101 12 [1,5,0,11,2,0,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step264244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264245⟩, True.intro⟩, True.intro⟩, step264246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264248 : Forces 13 101 13 [1,5,0,0,2,11,9,8,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step264249 : Forces 13 101 13 [1,5,12,0,2,11,9,8,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step264250 : Forces 13 101 13 [1,5,0,12,2,11,9,8,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step264251 : Forces 13 101 13 [1,5,0,0,2,11,9,8,10,12,4,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step176304 : Forces 13 101 12 [1,5,0,0,2,11,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step264248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264249⟩, step264250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176305 : Forces 13 101 12 [1,5,0,0,2,0,9,8,10,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step109544 : Forces 13 101 11 [1,5,0,0,2,0,9,8,10,0,4,3] [] Required := by
  refine splitGap ?_ step176301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176302⟩, step176303⟩, True.intro⟩, step176304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109545 : Forces 13 101 11 [1,5,0,0,2,0,9,8,0,10,4,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step57366 : Forces 13 101 10 [1,5,0,0,2,0,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step109540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109541⟩, step109542⟩, True.intro⟩, step109543⟩, True.intro⟩, True.intro⟩, step109544⟩, step109545⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
