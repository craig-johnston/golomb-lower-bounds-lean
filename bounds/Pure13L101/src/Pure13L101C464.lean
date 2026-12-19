import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step60962 : Forces 13 101 10 [1,5,0,0,8,0,0,0,2,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step113638 : Forces 13 101 11 [1,5,9,0,8,0,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step113639 : Forces 13 101 11 [1,5,9,10,8,0,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step181362 : Forces 13 101 12 [1,5,9,0,8,10,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181363 : Forces 13 101 12 [1,5,9,11,8,10,0,0,2,0,3,4] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step269196 : Forces 13 101 13 [1,5,9,0,8,10,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269197 : Forces 13 101 13 [1,5,9,12,8,10,11,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step269198 : Forces 13 101 13 [1,5,9,0,8,10,11,12,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269199 : Forces 13 101 13 [1,5,9,0,8,10,11,0,2,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step181364 : Forces 13 101 12 [1,5,9,0,8,10,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269198⟩, True.intro⟩, step269199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269200 : Forces 13 101 13 [1,5,9,0,8,10,0,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step269201 : Forces 13 101 13 [1,5,9,12,8,10,0,11,2,0,3,4] [] Required := by
  refine priced 9999 [(1111,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step445165 : Forces 13 101 17 [1,5,9,0,8,10,12,11,2,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445166 : Forces 13 101 17 [1,5,9,16,8,10,12,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step445167 : Forces 13 101 17 [1,5,9,0,8,10,12,11,2,16,3,4] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step434121 : Forces 13 101 16 [1,5,9,0,8,10,12,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step445165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408711 : Forces 13 101 15 [1,5,9,0,8,10,12,11,2,0,3,4] [] Required := by
  refine advance 0 3 ?_ step434121
  decide +kernel

theorem step358524 : Forces 13 101 14 [1,5,9,0,8,10,12,11,2,0,3,4] [] Required := by
  refine advance 1 3 ?_ step408711
  decide +kernel

theorem step269202 : Forces 13 101 13 [1,5,9,0,8,10,12,11,2,0,3,4] [] Required := by
  refine advance 7 9 ?_ step358524
  decide +kernel

theorem step269203 : Forces 13 101 13 [1,5,9,0,8,10,0,11,2,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step181365 : Forces 13 101 12 [1,5,9,0,8,10,0,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269201⟩, True.intro⟩, True.intro⟩, step269202⟩, True.intro⟩, True.intro⟩, step269203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181366 : Forces 13 101 12 [1,5,9,0,8,10,0,0,2,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step113640 : Forces 13 101 11 [1,5,9,0,8,10,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181363⟩, True.intro⟩, True.intro⟩, step181364⟩, step181365⟩, True.intro⟩, step181366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181367 : Forces 13 101 12 [1,5,9,0,8,0,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181368 : Forces 13 101 12 [1,5,9,11,8,0,10,0,2,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269204 : Forces 13 101 13 [1,5,9,0,8,11,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269205 : Forces 13 101 13 [1,5,9,12,8,11,10,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step269206 : Forces 13 101 13 [1,5,9,0,8,11,10,12,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269207 : Forces 13 101 13 [1,5,9,0,8,11,10,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181369 : Forces 13 101 12 [1,5,9,0,8,11,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269206⟩, True.intro⟩, step269207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269208 : Forces 13 101 13 [1,5,9,0,8,0,10,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step269209 : Forces 13 101 13 [1,5,9,12,8,0,10,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step445168 : Forces 13 101 17 [1,5,9,0,8,12,10,11,2,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445169 : Forces 13 101 17 [1,5,9,16,8,12,10,11,2,0,3,4] [] Required := by
  refine collision 2 5 5 8 33 ?_
  decide +kernel

theorem step445170 : Forces 13 101 17 [1,5,9,0,8,12,10,11,2,16,3,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step434122 : Forces 13 101 16 [1,5,9,0,8,12,10,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step445168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408712 : Forces 13 101 15 [1,5,9,0,8,12,10,11,2,0,3,4] [] Required := by
  refine advance 0 3 ?_ step434122
  decide +kernel

theorem step358525 : Forces 13 101 14 [1,5,9,0,8,12,10,11,2,0,3,4] [] Required := by
  refine advance 1 3 ?_ step408712
  decide +kernel

theorem step269210 : Forces 13 101 13 [1,5,9,0,8,12,10,11,2,0,3,4] [] Required := by
  refine advance 7 9 ?_ step358525
  decide +kernel

theorem step269211 : Forces 13 101 13 [1,5,9,0,8,0,10,11,2,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step181370 : Forces 13 101 12 [1,5,9,0,8,0,10,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269209⟩, True.intro⟩, step269210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181371 : Forces 13 101 12 [1,5,9,0,8,0,10,0,2,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step113641 : Forces 13 101 11 [1,5,9,0,8,0,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181368⟩, True.intro⟩, step181369⟩, True.intro⟩, step181370⟩, True.intro⟩, step181371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113642 : Forces 13 101 11 [1,5,9,0,8,0,0,10,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c731468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step113643 : Forces 13 101 11 [1,5,9,0,8,0,0,0,2,10,3,4] [] Required := by
  refine collision 0 3 8 11 15 ?_
  decide +kernel

theorem step60963 : Forces 13 101 10 [1,5,9,0,8,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113639⟩, True.intro⟩, step113640⟩, step113641⟩, step113642⟩, True.intro⟩, step113643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113644 : Forces 13 101 11 [1,5,0,9,8,0,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step113645 : Forces 13 101 11 [1,5,10,9,8,0,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step181372 : Forces 13 101 12 [1,5,0,9,8,10,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181373 : Forces 13 101 12 [1,5,11,9,8,10,0,0,2,0,3,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step269212 : Forces 13 101 13 [1,5,0,9,8,10,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269213 : Forces 13 101 13 [1,5,12,9,8,10,11,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step269214 : Forces 13 101 13 [1,5,0,9,8,10,11,12,2,0,3,4] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269215 : Forces 13 101 13 [1,5,0,9,8,10,11,0,2,12,3,4] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step181374 : Forces 13 101 12 [1,5,0,9,8,10,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269214⟩, True.intro⟩, step269215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181375 : Forces 13 101 12 [1,5,0,9,8,10,0,11,2,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step181376 : Forces 13 101 12 [1,5,0,9,8,10,0,0,2,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step113646 : Forces 13 101 11 [1,5,0,9,8,10,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181374⟩, step181375⟩, True.intro⟩, step181376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181377 : Forces 13 101 12 [1,5,0,9,8,0,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181378 : Forces 13 101 12 [1,5,11,9,8,0,10,0,2,0,3,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step269216 : Forces 13 101 13 [1,5,0,9,8,11,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269217 : Forces 13 101 13 [1,5,12,9,8,11,10,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step269218 : Forces 13 101 13 [1,5,0,9,8,11,10,12,2,0,3,4] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269219 : Forces 13 101 13 [1,5,0,9,8,11,10,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181379 : Forces 13 101 12 [1,5,0,9,8,11,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269218⟩, True.intro⟩, step269219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181380 : Forces 13 101 12 [1,5,0,9,8,0,10,11,2,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c9314398834518828c2),(527,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step181381 : Forces 13 101 12 [1,5,0,9,8,0,10,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113647 : Forces 13 101 11 [1,5,0,9,8,0,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181378⟩, True.intro⟩, True.intro⟩, step181379⟩, True.intro⟩, step181380⟩, True.intro⟩, step181381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113648 : Forces 13 101 11 [1,5,0,9,8,0,0,10,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step113649 : Forces 13 101 11 [1,5,0,9,8,0,0,0,2,10,3,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step60964 : Forces 13 101 10 [1,5,0,9,8,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113645⟩, True.intro⟩, True.intro⟩, step113646⟩, step113647⟩, step113648⟩, True.intro⟩, step113649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113650 : Forces 13 101 11 [1,5,0,0,8,9,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step181382 : Forces 13 101 12 [1,5,10,0,8,9,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181383 : Forces 13 101 12 [1,5,10,11,8,9,0,0,2,0,3,4] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step269220 : Forces 13 101 13 [1,5,10,0,8,9,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269221 : Forces 13 101 13 [1,5,10,12,8,9,11,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step358526 : Forces 13 101 14 [1,5,10,0,8,9,11,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358527 : Forces 13 101 14 [1,5,10,13,8,9,11,12,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step358528 : Forces 13 101 14 [1,5,10,0,8,9,11,12,2,13,3,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step269222 : Forces 13 101 13 [1,5,10,0,8,9,11,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269223 : Forces 13 101 13 [1,5,10,0,8,9,11,0,2,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step181384 : Forces 13 101 12 [1,5,10,0,8,9,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269222⟩, True.intro⟩, step269223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269224 : Forces 13 101 13 [1,5,10,0,8,9,0,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step269225 : Forces 13 101 13 [1,5,10,12,8,9,0,11,2,0,3,4] [] Required := by
  refine priced 9999 [(1111,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step408713 : Forces 13 101 15 [1,5,10,0,8,9,12,11,2,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408714 : Forces 13 101 15 [1,5,10,14,8,9,12,11,2,0,3,4] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step408715 : Forces 13 101 15 [1,5,10,0,8,9,12,11,2,14,3,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358529 : Forces 13 101 14 [1,5,10,0,8,9,12,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step408713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269226 : Forces 13 101 13 [1,5,10,0,8,9,12,11,2,0,3,4] [] Required := by
  refine advance 7 9 ?_ step358529
  decide +kernel

theorem step269227 : Forces 13 101 13 [1,5,10,0,8,9,0,11,2,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step181385 : Forces 13 101 12 [1,5,10,0,8,9,0,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269225⟩, True.intro⟩, True.intro⟩, step269226⟩, True.intro⟩, True.intro⟩, step269227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181386 : Forces 13 101 12 [1,5,10,0,8,9,0,0,2,11,3,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step113651 : Forces 13 101 11 [1,5,10,0,8,9,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181383⟩, True.intro⟩, True.intro⟩, step181384⟩, step181385⟩, True.intro⟩, step181386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181387 : Forces 13 101 12 [1,5,0,10,8,9,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181388 : Forces 13 101 12 [1,5,11,10,8,9,0,0,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step269228 : Forces 13 101 13 [1,5,0,10,8,9,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269229 : Forces 13 101 13 [1,5,12,10,8,9,11,0,2,0,3,4] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step269230 : Forces 13 101 13 [1,5,0,10,8,9,11,12,2,0,3,4] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269231 : Forces 13 101 13 [1,5,0,10,8,9,11,0,2,12,3,4] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step181389 : Forces 13 101 12 [1,5,0,10,8,9,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269230⟩, True.intro⟩, step269231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181390 : Forces 13 101 12 [1,5,0,10,8,9,0,11,2,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step181391 : Forces 13 101 12 [1,5,0,10,8,9,0,0,2,11,3,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step113652 : Forces 13 101 11 [1,5,0,10,8,9,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181389⟩, step181390⟩, True.intro⟩, step181391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181392 : Forces 13 101 12 [1,5,0,0,8,9,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181393 : Forces 13 101 12 [1,5,11,0,8,9,10,0,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step181394 : Forces 13 101 12 [1,5,0,11,8,9,10,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step269232 : Forces 13 101 13 [1,5,0,0,8,9,10,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step269233 : Forces 13 101 13 [1,5,12,0,8,9,10,11,2,0,3,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step269234 : Forces 13 101 13 [1,5,0,12,8,9,10,11,2,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step269235 : Forces 13 101 13 [1,5,0,0,8,9,10,11,2,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181395 : Forces 13 101 12 [1,5,0,0,8,9,10,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269233⟩, step269234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181396 : Forces 13 101 12 [1,5,0,0,8,9,10,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step113653 : Forces 13 101 11 [1,5,0,0,8,9,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181393⟩, step181394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181395⟩, True.intro⟩, step181396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181397 : Forces 13 101 12 [1,5,0,0,8,9,0,10,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step181398 : Forces 13 101 12 [1,5,11,0,8,9,0,10,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step181399 : Forces 13 101 12 [1,5,0,11,8,9,0,10,2,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step181400 : Forces 13 101 12 [1,5,0,0,8,9,11,10,2,0,3,4] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step181401 : Forces 13 101 12 [1,5,0,0,8,9,0,10,2,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step113654 : Forces 13 101 11 [1,5,0,0,8,9,0,10,2,0,3,4] [] Required := by
  refine splitGap ?_ step181397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181398⟩, step181399⟩, True.intro⟩, True.intro⟩, step181400⟩, True.intro⟩, True.intro⟩, step181401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113655 : Forces 13 101 11 [1,5,0,0,8,9,0,0,2,10,3,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step60965 : Forces 13 101 10 [1,5,0,0,8,9,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113651⟩, step113652⟩, True.intro⟩, True.intro⟩, step113653⟩, step113654⟩, True.intro⟩, step113655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113656 : Forces 13 101 11 [1,5,0,0,8,0,9,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step181402 : Forces 13 101 12 [1,5,10,0,8,0,9,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181403 : Forces 13 101 12 [1,5,10,11,8,0,9,0,2,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269236 : Forces 13 101 13 [1,5,10,0,8,11,9,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269237 : Forces 13 101 13 [1,5,10,12,8,11,9,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step358530 : Forces 13 101 14 [1,5,10,0,8,11,9,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358531 : Forces 13 101 14 [1,5,10,13,8,11,9,12,2,0,3,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358532 : Forces 13 101 14 [1,5,10,0,8,11,9,12,2,13,3,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step269238 : Forces 13 101 13 [1,5,10,0,8,11,9,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269239 : Forces 13 101 13 [1,5,10,0,8,11,9,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181404 : Forces 13 101 12 [1,5,10,0,8,11,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269238⟩, True.intro⟩, step269239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269240 : Forces 13 101 13 [1,5,10,0,8,0,9,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step269241 : Forces 13 101 13 [1,5,10,12,8,0,9,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step269242 : Forces 13 101 13 [1,5,10,0,8,12,9,11,2,0,3,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step269243 : Forces 13 101 13 [1,5,10,0,8,0,9,11,2,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step181405 : Forces 13 101 12 [1,5,10,0,8,0,9,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269241⟩, True.intro⟩, step269242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181406 : Forces 13 101 12 [1,5,10,0,8,0,9,0,2,11,3,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step113657 : Forces 13 101 11 [1,5,10,0,8,0,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181403⟩, True.intro⟩, step181404⟩, True.intro⟩, step181405⟩, True.intro⟩, step181406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181407 : Forces 13 101 12 [1,5,0,10,8,0,9,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181408 : Forces 13 101 12 [1,5,11,10,8,0,9,0,2,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269244 : Forces 13 101 13 [1,5,0,10,8,11,9,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269245 : Forces 13 101 13 [1,5,12,10,8,11,9,0,2,0,3,4] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step269246 : Forces 13 101 13 [1,5,0,10,8,11,9,12,2,0,3,4] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269247 : Forces 13 101 13 [1,5,0,10,8,11,9,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181409 : Forces 13 101 12 [1,5,0,10,8,11,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269246⟩, True.intro⟩, step269247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181410 : Forces 13 101 12 [1,5,0,10,8,0,9,11,2,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c9314398834518828c2),(527,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step181411 : Forces 13 101 12 [1,5,0,10,8,0,9,0,2,11,3,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step113658 : Forces 13 101 11 [1,5,0,10,8,0,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181408⟩, True.intro⟩, True.intro⟩, step181409⟩, True.intro⟩, step181410⟩, True.intro⟩, step181411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181412 : Forces 13 101 12 [1,5,0,0,8,10,9,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269248 : Forces 13 101 13 [1,5,11,0,8,10,9,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358533 : Forces 13 101 14 [1,5,11,12,8,10,9,0,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step408716 : Forces 13 101 15 [1,5,11,12,8,10,9,13,2,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step408717 : Forces 13 101 15 [1,5,11,12,8,10,9,13,2,14,3,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step358534 : Forces 13 101 14 [1,5,11,12,8,10,9,13,2,0,3,4] [] Required := by
  refine splitGap ?_ step408716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358535 : Forces 13 101 14 [1,5,11,12,8,10,9,0,2,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step269249 : Forces 13 101 13 [1,5,11,12,8,10,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step358533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358534⟩, True.intro⟩, step358535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358536 : Forces 13 101 14 [1,5,11,0,8,10,9,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358537 : Forces 13 101 14 [1,5,11,13,8,10,9,12,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step358538 : Forces 13 101 14 [1,5,11,0,8,10,9,12,2,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step269250 : Forces 13 101 13 [1,5,11,0,8,10,9,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269251 : Forces 13 101 13 [1,5,11,0,8,10,9,0,2,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181413 : Forces 13 101 12 [1,5,11,0,8,10,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269250⟩, True.intro⟩, step269251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181414 : Forces 13 101 12 [1,5,0,11,8,10,9,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step181415 : Forces 13 101 12 [1,5,0,0,8,10,9,11,2,0,3,4] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2)] ?_
  decide +kernel

theorem step181416 : Forces 13 101 12 [1,5,0,0,8,10,9,0,2,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step113659 : Forces 13 101 11 [1,5,0,0,8,10,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181413⟩, step181414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181415⟩, True.intro⟩, step181416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113660 : Forces 13 101 11 [1,5,0,0,8,0,9,10,2,0,3,4] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step113661 : Forces 13 101 11 [1,5,0,0,8,0,9,0,2,10,3,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step60966 : Forces 13 101 10 [1,5,0,0,8,0,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113657⟩, step113658⟩, True.intro⟩, step113659⟩, True.intro⟩, step113660⟩, True.intro⟩, step113661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60967 : Forces 13 101 10 [1,5,0,0,8,0,0,9,2,0,3,4] [] Required := by
  refine priced 10000 [(333,p 0x32629231482e992628f34518828c2),(334,p 0x32629231482a992628d34518828c2),(333,p 0x326292314826990628d2c518828c2),(333,p 0x631818c6)] ?_
  decide +kernel

theorem step60968 : Forces 13 101 10 [1,5,0,0,8,0,0,0,2,9,3,4] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step28510 : Forces 13 101 9 [1,5,0,0,8,0,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step60962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60963⟩, step60964⟩, True.intro⟩, step60965⟩, step60966⟩, step60967⟩, True.intro⟩, step60968⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
