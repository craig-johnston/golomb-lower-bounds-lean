import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96363 : Forces 13 101 10 [3,1,0,0,7,0,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step96364 : Forces 13 101 10 [3,1,9,0,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629255344731468a41852082902),(2,p 0xa52889e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step161257 : Forces 13 101 11 [3,1,0,9,7,0,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step161258 : Forces 13 101 11 [3,1,10,9,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step246259 : Forces 13 101 12 [3,1,0,9,7,10,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246260 : Forces 13 101 12 [3,1,11,9,7,10,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step342377 : Forces 13 101 13 [3,1,0,9,7,10,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342378 : Forces 13 101 13 [3,1,12,9,7,10,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step342379 : Forces 13 101 13 [3,1,0,9,7,10,11,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step342380 : Forces 13 101 13 [3,1,0,9,7,10,11,0,5,12,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step246261 : Forces 13 101 12 [3,1,0,9,7,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342379⟩, True.intro⟩, step342380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246262 : Forces 13 101 12 [3,1,0,9,7,10,0,11,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step246263 : Forces 13 101 12 [3,1,0,9,7,10,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step161259 : Forces 13 101 11 [3,1,0,9,7,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246261⟩, step246262⟩, True.intro⟩, step246263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246264 : Forces 13 101 12 [3,1,0,9,7,0,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246265 : Forces 13 101 12 [3,1,11,9,7,0,10,0,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step342381 : Forces 13 101 13 [3,1,0,9,7,11,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342382 : Forces 13 101 13 [3,1,12,9,7,11,10,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step342383 : Forces 13 101 13 [3,1,0,9,7,11,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step342384 : Forces 13 101 13 [3,1,0,9,7,11,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step246266 : Forces 13 101 12 [3,1,0,9,7,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342383⟩, True.intro⟩, step342384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246267 : Forces 13 101 12 [3,1,0,9,7,0,10,11,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step246268 : Forces 13 101 12 [3,1,0,9,7,0,10,0,5,11,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161260 : Forces 13 101 11 [3,1,0,9,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246265⟩, True.intro⟩, True.intro⟩, step246266⟩, True.intro⟩, step246267⟩, True.intro⟩, step246268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246269 : Forces 13 101 12 [3,1,0,9,7,0,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step246270 : Forces 13 101 12 [3,1,11,9,7,0,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342385 : Forces 13 101 13 [3,1,0,9,7,11,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342386 : Forces 13 101 13 [3,1,12,9,7,11,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step342387 : Forces 13 101 13 [3,1,0,9,7,11,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step342388 : Forces 13 101 13 [3,1,0,9,7,11,0,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step246271 : Forces 13 101 12 [3,1,0,9,7,11,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342387⟩, True.intro⟩, True.intro⟩, step342388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342389 : Forces 13 101 13 [3,1,0,9,7,0,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342390 : Forces 13 101 13 [3,1,12,9,7,0,11,10,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step400449 : Forces 13 101 14 [3,1,0,9,7,12,11,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400450 : Forces 13 101 14 [3,1,13,9,7,12,11,10,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step400451 : Forces 13 101 14 [3,1,0,9,7,12,11,10,5,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step342391 : Forces 13 101 13 [3,1,0,9,7,12,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step400449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342392 : Forces 13 101 13 [3,1,0,9,7,0,11,10,5,12,6,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step246272 : Forces 13 101 12 [3,1,0,9,7,0,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342390⟩, True.intro⟩, True.intro⟩, step342391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246273 : Forces 13 101 12 [3,1,0,9,7,0,0,10,5,11,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161261 : Forces 13 101 11 [3,1,0,9,7,0,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246270⟩, True.intro⟩, True.intro⟩, step246271⟩, step246272⟩, True.intro⟩, True.intro⟩, step246273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161262 : Forces 13 101 11 [3,1,0,9,7,0,0,0,5,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step96365 : Forces 13 101 10 [3,1,0,9,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161258⟩, True.intro⟩, True.intro⟩, step161259⟩, step161260⟩, step161261⟩, True.intro⟩, step161262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161263 : Forces 13 101 11 [3,1,0,0,7,9,0,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step342393 : Forces 13 101 13 [3,1,10,0,7,9,0,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step342394 : Forces 13 101 13 [3,1,10,12,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(638,p 0x19314932992730839439c8),(426,p 0x1931492a990730839439c8),(213,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step400452 : Forces 13 101 14 [3,1,10,0,7,9,12,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step400453 : Forces 13 101 14 [3,1,10,13,7,9,12,0,5,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e),(2857,p 0x4210)] ?_
  decide +kernel

theorem step443831 : Forces 13 101 16 [3,1,10,0,7,9,12,13,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443832 : Forces 13 101 16 [3,1,10,15,7,9,12,13,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step443833 : Forces 13 101 16 [3,1,10,0,7,9,12,13,5,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step430753 : Forces 13 101 15 [3,1,10,0,7,9,12,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step443831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400454 : Forces 13 101 14 [3,1,10,0,7,9,12,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430753
  decide +kernel

theorem step400455 : Forces 13 101 14 [3,1,10,0,7,9,12,0,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342395 : Forces 13 101 13 [3,1,10,0,7,9,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400454⟩, True.intro⟩, step400455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342396 : Forces 13 101 13 [3,1,10,0,7,9,0,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step342397 : Forces 13 101 13 [3,1,10,0,7,9,0,0,5,12,6,2] [] Required := by
  refine priced 11 [(1,p 0x1344739858841842082102),(2,p 0x134473982908),(1,p 0x133c73982908)] ?_
  decide +kernel

theorem step246274 : Forces 13 101 12 [3,1,10,0,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step342394⟩, True.intro⟩, True.intro⟩, step342395⟩, step342396⟩, True.intro⟩, step342397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161264 : Forces 13 101 11 [3,1,10,0,7,9,0,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step246274
  decide +kernel

theorem step246275 : Forces 13 101 12 [3,1,0,10,7,9,0,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246276 : Forces 13 101 12 [3,1,11,10,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step342398 : Forces 13 101 13 [3,1,0,10,7,9,11,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342399 : Forces 13 101 13 [3,1,12,10,7,9,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step342400 : Forces 13 101 13 [3,1,0,10,7,9,11,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step342401 : Forces 13 101 13 [3,1,0,10,7,9,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step246277 : Forces 13 101 12 [3,1,0,10,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342400⟩, True.intro⟩, step342401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246278 : Forces 13 101 12 [3,1,0,10,7,9,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step246279 : Forces 13 101 12 [3,1,0,10,7,9,0,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step161265 : Forces 13 101 11 [3,1,0,10,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246277⟩, step246278⟩, True.intro⟩, step246279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246280 : Forces 13 101 12 [3,1,0,0,7,9,10,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step400456 : Forces 13 101 14 [3,1,11,0,7,9,10,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step430754 : Forces 13 101 15 [3,1,11,13,7,9,10,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step430755 : Forces 13 101 15 [3,1,11,13,7,9,10,14,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step430756 : Forces 13 101 15 [3,1,11,13,7,9,10,0,5,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step400457 : Forces 13 101 14 [3,1,11,13,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step430754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430755⟩, True.intro⟩, step430756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430757 : Forces 13 101 15 [3,1,11,0,7,9,10,13,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step430758 : Forces 13 101 15 [3,1,11,14,7,9,10,13,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step430759 : Forces 13 101 15 [3,1,11,0,7,9,10,13,5,14,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step400458 : Forces 13 101 14 [3,1,11,0,7,9,10,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step430757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400459 : Forces 13 101 14 [3,1,11,0,7,9,10,0,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step342402 : Forces 13 101 13 [3,1,11,0,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400458⟩, True.intro⟩, step400459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246281 : Forces 13 101 12 [3,1,11,0,7,9,10,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342402
  decide +kernel

theorem step342403 : Forces 13 101 13 [3,1,0,11,7,9,10,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342404 : Forces 13 101 13 [3,1,12,11,7,9,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step342405 : Forces 13 101 13 [3,1,0,11,7,9,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step342406 : Forces 13 101 13 [3,1,0,11,7,9,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step246282 : Forces 13 101 12 [3,1,0,11,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342405⟩, True.intro⟩, step342406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246283 : Forces 13 101 12 [3,1,0,0,7,9,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step246284 : Forces 13 101 12 [3,1,0,0,7,9,10,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step161266 : Forces 13 101 11 [3,1,0,0,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246281⟩, step246282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246283⟩, True.intro⟩, step246284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246285 : Forces 13 101 12 [3,1,0,0,7,9,0,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step246286 : Forces 13 101 12 [3,1,11,0,7,9,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342407 : Forces 13 101 13 [3,1,0,11,7,9,0,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342408 : Forces 13 101 13 [3,1,12,11,7,9,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step342409 : Forces 13 101 13 [3,1,0,11,7,9,12,10,5,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step342410 : Forces 13 101 13 [3,1,0,11,7,9,0,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step246287 : Forces 13 101 12 [3,1,0,11,7,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342409⟩, True.intro⟩, True.intro⟩, step342410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342411 : Forces 13 101 13 [3,1,0,0,7,9,11,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342412 : Forces 13 101 13 [3,1,12,0,7,9,11,10,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step400460 : Forces 13 101 14 [3,1,0,12,7,9,11,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400461 : Forces 13 101 14 [3,1,13,12,7,9,11,10,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step400462 : Forces 13 101 14 [3,1,0,12,7,9,11,10,5,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step342413 : Forces 13 101 13 [3,1,0,12,7,9,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step400460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342414 : Forces 13 101 13 [3,1,0,0,7,9,11,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step246288 : Forces 13 101 12 [3,1,0,0,7,9,11,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342412⟩, step342413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246289 : Forces 13 101 12 [3,1,0,0,7,9,0,10,5,11,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161267 : Forces 13 101 11 [3,1,0,0,7,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246286⟩, step246287⟩, True.intro⟩, True.intro⟩, step246288⟩, True.intro⟩, True.intro⟩, step246289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161268 : Forces 13 101 11 [3,1,0,0,7,9,0,0,5,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step96366 : Forces 13 101 10 [3,1,0,0,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161264⟩, step161265⟩, True.intro⟩, True.intro⟩, step161266⟩, step161267⟩, True.intro⟩, step161268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161269 : Forces 13 101 11 [3,1,0,0,7,0,9,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step342415 : Forces 13 101 13 [3,1,10,0,7,0,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step342416 : Forces 13 101 13 [3,1,10,12,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step400463 : Forces 13 101 14 [3,1,10,0,7,12,9,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step400464 : Forces 13 101 14 [3,1,10,13,7,12,9,0,5,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e),(2857,p 0x4210)] ?_
  decide +kernel

theorem step443834 : Forces 13 101 16 [3,1,10,0,7,12,9,13,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443835 : Forces 13 101 16 [3,1,10,15,7,12,9,13,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step443836 : Forces 13 101 16 [3,1,10,0,7,12,9,13,5,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step430760 : Forces 13 101 15 [3,1,10,0,7,12,9,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step443834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400465 : Forces 13 101 14 [3,1,10,0,7,12,9,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430760
  decide +kernel

theorem step400466 : Forces 13 101 14 [3,1,10,0,7,12,9,0,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342417 : Forces 13 101 13 [3,1,10,0,7,12,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400465⟩, True.intro⟩, step400466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400467 : Forces 13 101 14 [3,1,10,0,7,0,9,12,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step400468 : Forces 13 101 14 [3,1,10,13,7,0,9,12,5,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904473143188),(1428,p 0x318c)] ?_
  decide +kernel

theorem step443837 : Forces 13 101 16 [3,1,10,0,7,13,9,12,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443838 : Forces 13 101 16 [3,1,10,15,7,13,9,12,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step443839 : Forces 13 101 16 [3,1,10,0,7,13,9,12,5,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step430761 : Forces 13 101 15 [3,1,10,0,7,13,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step443837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400469 : Forces 13 101 14 [3,1,10,0,7,13,9,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430761
  decide +kernel

theorem step400470 : Forces 13 101 14 [3,1,10,0,7,0,9,12,5,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step342418 : Forces 13 101 13 [3,1,10,0,7,0,9,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step400467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400468⟩, True.intro⟩, step400469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342419 : Forces 13 101 13 [3,1,10,0,7,0,9,0,5,12,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step246290 : Forces 13 101 12 [3,1,10,0,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step342416⟩, True.intro⟩, step342417⟩, True.intro⟩, step342418⟩, True.intro⟩, step342419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161270 : Forces 13 101 11 [3,1,10,0,7,0,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step246290
  decide +kernel

theorem step246291 : Forces 13 101 12 [3,1,0,10,7,0,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246292 : Forces 13 101 12 [3,1,11,10,7,0,9,0,5,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step342420 : Forces 13 101 13 [3,1,0,10,7,11,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342421 : Forces 13 101 13 [3,1,12,10,7,11,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step342422 : Forces 13 101 13 [3,1,0,10,7,11,9,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step342423 : Forces 13 101 13 [3,1,0,10,7,11,9,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step246293 : Forces 13 101 12 [3,1,0,10,7,11,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342422⟩, True.intro⟩, step342423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342424 : Forces 13 101 13 [3,1,0,10,7,0,9,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342425 : Forces 13 101 13 [3,1,12,10,7,0,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step400471 : Forces 13 101 14 [3,1,0,10,7,12,9,11,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400472 : Forces 13 101 14 [3,1,13,10,7,12,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step400473 : Forces 13 101 14 [3,1,0,10,7,12,9,11,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342426 : Forces 13 101 13 [3,1,0,10,7,12,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step400471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342427 : Forces 13 101 13 [3,1,0,10,7,0,9,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step246294 : Forces 13 101 12 [3,1,0,10,7,0,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342425⟩, True.intro⟩, True.intro⟩, step342426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246295 : Forces 13 101 12 [3,1,0,10,7,0,9,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step161271 : Forces 13 101 11 [3,1,0,10,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246292⟩, True.intro⟩, True.intro⟩, step246293⟩, True.intro⟩, step246294⟩, True.intro⟩, step246295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246296 : Forces 13 101 12 [3,1,0,0,7,10,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step400474 : Forces 13 101 14 [3,1,11,0,7,10,9,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step430762 : Forces 13 101 15 [3,1,11,13,7,10,9,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step430763 : Forces 13 101 15 [3,1,11,13,7,10,9,14,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step430764 : Forces 13 101 15 [3,1,11,13,7,10,9,0,5,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step400475 : Forces 13 101 14 [3,1,11,13,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step430762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430763⟩, True.intro⟩, step430764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430765 : Forces 13 101 15 [3,1,11,0,7,10,9,13,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step430766 : Forces 13 101 15 [3,1,11,14,7,10,9,13,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step430767 : Forces 13 101 15 [3,1,11,0,7,10,9,13,5,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step400476 : Forces 13 101 14 [3,1,11,0,7,10,9,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step430765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400477 : Forces 13 101 14 [3,1,11,0,7,10,9,0,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step342428 : Forces 13 101 13 [3,1,11,0,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400476⟩, True.intro⟩, step400477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246297 : Forces 13 101 12 [3,1,11,0,7,10,9,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342428
  decide +kernel

theorem step342429 : Forces 13 101 13 [3,1,0,11,7,10,9,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342430 : Forces 13 101 13 [3,1,12,11,7,10,9,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step342431 : Forces 13 101 13 [3,1,0,11,7,10,9,12,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step342432 : Forces 13 101 13 [3,1,0,11,7,10,9,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step246298 : Forces 13 101 12 [3,1,0,11,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342431⟩, True.intro⟩, step342432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342433 : Forces 13 101 13 [3,1,0,0,7,10,9,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342434 : Forces 13 101 13 [3,1,12,0,7,10,9,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342435 : Forces 13 101 13 [3,1,0,12,7,10,9,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step342436 : Forces 13 101 13 [3,1,0,0,7,10,9,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step246299 : Forces 13 101 12 [3,1,0,0,7,10,9,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342434⟩, step342435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246300 : Forces 13 101 12 [3,1,0,0,7,10,9,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step161272 : Forces 13 101 11 [3,1,0,0,7,10,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246297⟩, step246298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246299⟩, True.intro⟩, step246300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246301 : Forces 13 101 12 [3,1,0,0,7,0,9,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step246302 : Forces 13 101 12 [3,1,11,0,7,0,9,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342437 : Forces 13 101 13 [3,1,0,11,7,0,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342438 : Forces 13 101 13 [3,1,12,11,7,0,9,10,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step342439 : Forces 13 101 13 [3,1,0,11,7,12,9,10,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step342440 : Forces 13 101 13 [3,1,0,11,7,0,9,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step246303 : Forces 13 101 12 [3,1,0,11,7,0,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342438⟩, True.intro⟩, True.intro⟩, step342439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342441 : Forces 13 101 13 [3,1,0,0,7,11,9,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step430768 : Forces 13 101 15 [3,1,12,0,7,11,9,10,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step430769 : Forces 13 101 15 [3,1,12,14,7,11,9,10,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step430770 : Forces 13 101 15 [3,1,12,0,7,11,9,10,5,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step400478 : Forces 13 101 14 [3,1,12,0,7,11,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step430768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342442 : Forces 13 101 13 [3,1,12,0,7,11,9,10,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step400478
  decide +kernel

theorem step342443 : Forces 13 101 13 [3,1,0,12,7,11,9,10,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step342444 : Forces 13 101 13 [3,1,0,0,7,11,9,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step246304 : Forces 13 101 12 [3,1,0,0,7,11,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342442⟩, step342443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246305 : Forces 13 101 12 [3,1,0,0,7,0,9,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step161273 : Forces 13 101 11 [3,1,0,0,7,0,9,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246302⟩, step246303⟩, True.intro⟩, step246304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161274 : Forces 13 101 11 [3,1,0,0,7,0,9,0,5,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96367 : Forces 13 101 10 [3,1,0,0,7,0,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161270⟩, step161271⟩, True.intro⟩, step161272⟩, True.intro⟩, step161273⟩, True.intro⟩, step161274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161275 : Forces 13 101 11 [3,1,0,0,7,0,0,9,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step161276 : Forces 13 101 11 [3,1,10,0,7,0,0,9,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step246306 : Forces 13 101 12 [3,1,0,10,7,0,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step246307 : Forces 13 101 12 [3,1,11,10,7,0,0,9,5,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step342445 : Forces 13 101 13 [3,1,0,10,7,11,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342446 : Forces 13 101 13 [3,1,12,10,7,11,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step400479 : Forces 13 101 14 [3,1,0,10,7,11,12,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400480 : Forces 13 101 14 [3,1,13,10,7,11,12,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400481 : Forces 13 101 14 [3,1,0,10,7,11,12,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step342447 : Forces 13 101 13 [3,1,0,10,7,11,12,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342448 : Forces 13 101 13 [3,1,0,10,7,11,0,9,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step246308 : Forces 13 101 12 [3,1,0,10,7,11,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342447⟩, True.intro⟩, True.intro⟩, step342448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342449 : Forces 13 101 13 [3,1,0,10,7,0,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342450 : Forces 13 101 13 [3,1,12,10,7,0,11,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c5245a904473143188),(1,p 0xa528318c),(2,p 0x318c)] ?_
  decide +kernel

theorem step400482 : Forces 13 101 14 [3,1,0,10,7,12,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400483 : Forces 13 101 14 [3,1,13,10,7,12,11,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400484 : Forces 13 101 14 [3,1,0,10,7,12,11,9,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step342451 : Forces 13 101 13 [3,1,0,10,7,12,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342452 : Forces 13 101 13 [3,1,0,10,7,0,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step246309 : Forces 13 101 12 [3,1,0,10,7,0,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342450⟩, True.intro⟩, True.intro⟩, step342451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246310 : Forces 13 101 12 [3,1,0,10,7,0,0,9,5,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step161277 : Forces 13 101 11 [3,1,0,10,7,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246307⟩, True.intro⟩, True.intro⟩, step246308⟩, step246309⟩, True.intro⟩, True.intro⟩, step246310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246311 : Forces 13 101 12 [3,1,0,0,7,10,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step246312 : Forces 13 101 12 [3,1,11,0,7,10,0,9,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step342453 : Forces 13 101 13 [3,1,0,11,7,10,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342454 : Forces 13 101 13 [3,1,12,11,7,10,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step400485 : Forces 13 101 14 [3,1,0,11,7,10,12,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400486 : Forces 13 101 14 [3,1,13,11,7,10,12,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400487 : Forces 13 101 14 [3,1,0,11,7,10,12,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step342455 : Forces 13 101 13 [3,1,0,11,7,10,12,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342456 : Forces 13 101 13 [3,1,0,11,7,10,0,9,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step246313 : Forces 13 101 12 [3,1,0,11,7,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342455⟩, True.intro⟩, True.intro⟩, step342456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342457 : Forces 13 101 13 [3,1,0,0,7,10,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443840 : Forces 13 101 16 [3,1,12,0,7,10,11,9,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443841 : Forces 13 101 16 [3,1,12,15,7,10,11,9,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step443842 : Forces 13 101 16 [3,1,12,0,7,10,11,9,5,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step430771 : Forces 13 101 15 [3,1,12,0,7,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step443840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400488 : Forces 13 101 14 [3,1,12,0,7,10,11,9,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step430771
  decide +kernel

theorem step342458 : Forces 13 101 13 [3,1,12,0,7,10,11,9,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step400488
  decide +kernel

theorem step400489 : Forces 13 101 14 [3,1,0,12,7,10,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400490 : Forces 13 101 14 [3,1,13,12,7,10,11,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400491 : Forces 13 101 14 [3,1,0,12,7,10,11,9,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step342459 : Forces 13 101 13 [3,1,0,12,7,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342460 : Forces 13 101 13 [3,1,0,0,7,10,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step246314 : Forces 13 101 12 [3,1,0,0,7,10,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342458⟩, step342459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246315 : Forces 13 101 12 [3,1,0,0,7,10,0,9,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step161278 : Forces 13 101 11 [3,1,0,0,7,10,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246312⟩, step246313⟩, True.intro⟩, True.intro⟩, step246314⟩, True.intro⟩, True.intro⟩, step246315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246316 : Forces 13 101 12 [3,1,0,0,7,0,10,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step400492 : Forces 13 101 14 [3,1,11,0,7,0,10,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step400493 : Forces 13 101 14 [3,1,11,13,7,0,10,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step449068 : Forces 13 101 17 [3,1,11,0,7,13,10,9,5,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449069 : Forces 13 101 17 [3,1,11,16,7,13,10,9,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step449070 : Forces 13 101 17 [3,1,11,0,7,13,10,9,5,16,6,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step443843 : Forces 13 101 16 [3,1,11,0,7,13,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step449068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430772 : Forces 13 101 15 [3,1,11,0,7,13,10,9,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step443843
  decide +kernel

theorem step400494 : Forces 13 101 14 [3,1,11,0,7,13,10,9,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step430772
  decide +kernel

theorem step400495 : Forces 13 101 14 [3,1,11,0,7,0,10,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step342461 : Forces 13 101 13 [3,1,11,0,7,0,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400493⟩, True.intro⟩, step400494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246317 : Forces 13 101 12 [3,1,11,0,7,0,10,9,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342461
  decide +kernel

theorem step342462 : Forces 13 101 13 [3,1,0,11,7,0,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342463 : Forces 13 101 13 [3,1,12,11,7,0,10,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step342464 : Forces 13 101 13 [3,1,0,11,7,12,10,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step342465 : Forces 13 101 13 [3,1,0,11,7,0,10,9,5,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step246318 : Forces 13 101 12 [3,1,0,11,7,0,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342463⟩, True.intro⟩, True.intro⟩, step342464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342466 : Forces 13 101 13 [3,1,0,0,7,11,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443844 : Forces 13 101 16 [3,1,12,0,7,11,10,9,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443845 : Forces 13 101 16 [3,1,12,15,7,11,10,9,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step443846 : Forces 13 101 16 [3,1,12,0,7,11,10,9,5,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step430773 : Forces 13 101 15 [3,1,12,0,7,11,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step443844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400496 : Forces 13 101 14 [3,1,12,0,7,11,10,9,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step430773
  decide +kernel

theorem step342467 : Forces 13 101 13 [3,1,12,0,7,11,10,9,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step400496
  decide +kernel

theorem step342468 : Forces 13 101 13 [3,1,0,12,7,11,10,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step342469 : Forces 13 101 13 [3,1,0,0,7,11,10,9,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step246319 : Forces 13 101 12 [3,1,0,0,7,11,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342467⟩, step342468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246320 : Forces 13 101 12 [3,1,0,0,7,0,10,9,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step161279 : Forces 13 101 11 [3,1,0,0,7,0,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246317⟩, step246318⟩, True.intro⟩, step246319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161280 : Forces 13 101 11 [3,1,0,0,7,0,0,9,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96368 : Forces 13 101 10 [3,1,0,0,7,0,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step161275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161276⟩, step161277⟩, True.intro⟩, step161278⟩, step161279⟩, True.intro⟩, True.intro⟩, step161280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96369 : Forces 13 101 10 [3,1,0,0,7,0,0,0,5,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47003 : Forces 13 101 9 [3,1,0,0,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step96363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96364⟩, step96365⟩, True.intro⟩, step96366⟩, step96367⟩, step96368⟩, True.intro⟩, step96369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20502 : Forces 13 101 8 [3,1,0,0,7,0,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47003
  decide +kernel

end Pure13L101
