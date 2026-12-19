import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62652 : Forces 13 101 10 [1,3,0,0,7,0,5,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step115564 : Forces 13 101 11 [1,3,9,0,7,0,5,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step115565 : Forces 13 101 11 [1,3,9,10,7,0,5,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step115566 : Forces 13 101 11 [1,3,9,0,7,10,5,0,0,0,2,6] [] Required := by
  refine priced 10002 [(435,p 0x195d3250710830841478a41852082902),(1739,p 0x5d344841c2108),(2174,p 0x174c84202108),(1739,p 0x4c84202108)] ?_
  decide +kernel

theorem step115567 : Forces 13 101 11 [1,3,9,0,7,0,5,10,0,0,2,6] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step183563 : Forces 13 101 12 [1,3,9,0,7,0,5,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step183564 : Forces 13 101 12 [1,3,9,11,7,0,5,0,10,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step183565 : Forces 13 101 12 [1,3,9,0,7,11,5,0,10,0,2,6] [] Required := by
  refine priced 9999 [(833,p 0x64c524992838841868a41852082902),(2500,p 0x16a5084202108),(3334,p 0x4210)] ?_
  decide +kernel

theorem step409292 : Forces 13 101 15 [1,3,9,0,7,0,5,11,10,0,2,6] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409293 : Forces 13 101 15 [1,3,9,14,7,0,5,11,10,0,2,6] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step409294 : Forces 13 101 15 [1,3,9,0,7,14,5,11,10,0,2,6] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step409295 : Forces 13 101 15 [1,3,9,0,7,0,5,11,10,14,2,6] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step359389 : Forces 13 101 14 [1,3,9,0,7,0,5,11,10,0,2,6] [] Required := by
  refine splitGap ?_ step409292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409293⟩, True.intro⟩, step409294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271328 : Forces 13 101 13 [1,3,9,0,7,0,5,11,10,0,2,6] [] Required := by
  refine advance 0 3 ?_ step359389
  decide +kernel

theorem step183566 : Forces 13 101 12 [1,3,9,0,7,0,5,11,10,0,2,6] [] Required := by
  refine advance 1 3 ?_ step271328
  decide +kernel

theorem step183567 : Forces 13 101 12 [1,3,9,0,7,0,5,0,10,11,2,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step115568 : Forces 13 101 11 [1,3,9,0,7,0,5,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step183563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183564⟩, True.intro⟩, step183565⟩, True.intro⟩, step183566⟩, True.intro⟩, step183567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115569 : Forces 13 101 11 [1,3,9,0,7,0,5,0,0,10,2,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62653 : Forces 13 101 10 [1,3,9,0,7,0,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115565⟩, True.intro⟩, step115566⟩, True.intro⟩, step115567⟩, step115568⟩, step115569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115570 : Forces 13 101 11 [1,3,0,9,7,0,5,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115571 : Forces 13 101 11 [1,3,10,9,7,0,5,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step183568 : Forces 13 101 12 [1,3,0,9,7,10,5,0,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step183569 : Forces 13 101 12 [1,3,11,9,7,10,5,0,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step183570 : Forces 13 101 12 [1,3,0,9,7,10,5,11,0,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step271329 : Forces 13 101 13 [1,3,0,9,7,10,5,0,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271330 : Forces 13 101 13 [1,3,12,9,7,10,5,0,11,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271331 : Forces 13 101 13 [1,3,0,9,7,10,5,12,11,0,2,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step271332 : Forces 13 101 13 [1,3,0,9,7,10,5,0,11,12,2,6] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step183571 : Forces 13 101 12 [1,3,0,9,7,10,5,0,11,0,2,6] [] Required := by
  refine splitGap ?_ step271329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271331⟩, True.intro⟩, step271332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271333 : Forces 13 101 13 [1,3,0,9,7,10,5,0,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step271334 : Forces 13 101 13 [1,3,12,9,7,10,5,0,0,11,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271335 : Forces 13 101 13 [1,3,0,9,7,10,5,12,0,11,2,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step271336 : Forces 13 101 13 [1,3,0,9,7,10,5,0,12,11,2,6] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step183572 : Forces 13 101 12 [1,3,0,9,7,10,5,0,0,11,2,6] [] Required := by
  refine splitGap ?_ step271333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271335⟩, step271336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115572 : Forces 13 101 11 [1,3,0,9,7,10,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step183568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183570⟩, step183571⟩, step183572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183573 : Forces 13 101 12 [1,3,0,9,7,0,5,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183574 : Forces 13 101 12 [1,3,11,9,7,0,5,10,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step183575 : Forces 13 101 12 [1,3,0,9,7,11,5,10,0,0,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step183576 : Forces 13 101 12 [1,3,0,9,7,0,5,10,11,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271337 : Forces 13 101 13 [1,3,0,9,7,0,5,10,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step271338 : Forces 13 101 13 [1,3,12,9,7,0,5,10,0,11,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271339 : Forces 13 101 13 [1,3,0,9,7,12,5,10,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step271340 : Forces 13 101 13 [1,3,0,9,7,0,5,10,12,11,2,6] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step183577 : Forces 13 101 12 [1,3,0,9,7,0,5,10,0,11,2,6] [] Required := by
  refine splitGap ?_ step271337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271338⟩, True.intro⟩, True.intro⟩, step271339⟩, True.intro⟩, True.intro⟩, step271340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115573 : Forces 13 101 11 [1,3,0,9,7,0,5,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step183573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183574⟩, True.intro⟩, True.intro⟩, step183575⟩, True.intro⟩, True.intro⟩, step183576⟩, step183577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183578 : Forces 13 101 12 [1,3,0,9,7,0,5,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step183579 : Forces 13 101 12 [1,3,11,9,7,0,5,0,10,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step183580 : Forces 13 101 12 [1,3,0,9,7,11,5,0,10,0,2,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step183581 : Forces 13 101 12 [1,3,0,9,7,0,5,11,10,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step271341 : Forces 13 101 13 [1,3,0,9,7,0,5,0,10,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step271342 : Forces 13 101 13 [1,3,12,9,7,0,5,0,10,11,2,6] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step271343 : Forces 13 101 13 [1,3,0,9,7,12,5,0,10,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step271344 : Forces 13 101 13 [1,3,0,9,7,0,5,12,10,11,2,6] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step183582 : Forces 13 101 12 [1,3,0,9,7,0,5,0,10,11,2,6] [] Required := by
  refine splitGap ?_ step271341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271342⟩, True.intro⟩, True.intro⟩, step271343⟩, True.intro⟩, step271344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115574 : Forces 13 101 11 [1,3,0,9,7,0,5,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step183578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183579⟩, True.intro⟩, True.intro⟩, step183580⟩, True.intro⟩, step183581⟩, True.intro⟩, step183582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183583 : Forces 13 101 12 [1,3,0,9,7,0,5,0,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step183584 : Forces 13 101 12 [1,3,11,9,7,0,5,0,0,10,2,6] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step183585 : Forces 13 101 12 [1,3,0,9,7,11,5,0,0,10,2,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step183586 : Forces 13 101 12 [1,3,0,9,7,0,5,11,0,10,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step359390 : Forces 13 101 14 [1,3,0,9,7,0,5,0,11,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step359391 : Forces 13 101 14 [1,3,13,9,7,0,5,0,11,10,2,6] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step359392 : Forces 13 101 14 [1,3,0,9,7,13,5,0,11,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step359393 : Forces 13 101 14 [1,3,0,9,7,0,5,13,11,10,2,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step271345 : Forces 13 101 13 [1,3,0,9,7,0,5,0,11,10,2,6] [] Required := by
  refine splitGap ?_ step359390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359391⟩, True.intro⟩, True.intro⟩, step359392⟩, True.intro⟩, step359393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183587 : Forces 13 101 12 [1,3,0,9,7,0,5,0,11,10,2,6] [] Required := by
  refine advance 9 11 ?_ step271345
  decide +kernel

theorem step115575 : Forces 13 101 11 [1,3,0,9,7,0,5,0,0,10,2,6] [] Required := by
  refine splitGap ?_ step183583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183584⟩, True.intro⟩, True.intro⟩, step183585⟩, True.intro⟩, step183586⟩, step183587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62654 : Forces 13 101 10 [1,3,0,9,7,0,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115571⟩, True.intro⟩, True.intro⟩, step115572⟩, True.intro⟩, step115573⟩, step115574⟩, step115575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115576 : Forces 13 101 11 [1,3,0,0,7,9,5,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step115577 : Forces 13 101 11 [1,3,10,0,7,9,5,0,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step183588 : Forces 13 101 12 [1,3,0,10,7,9,5,0,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step183589 : Forces 13 101 12 [1,3,11,10,7,9,5,0,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step183590 : Forces 13 101 12 [1,3,0,10,7,9,5,11,0,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step271346 : Forces 13 101 13 [1,3,0,10,7,9,5,0,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271347 : Forces 13 101 13 [1,3,12,10,7,9,5,0,11,0,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step271348 : Forces 13 101 13 [1,3,0,10,7,9,5,12,11,0,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step271349 : Forces 13 101 13 [1,3,0,10,7,9,5,0,11,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183591 : Forces 13 101 12 [1,3,0,10,7,9,5,0,11,0,2,6] [] Required := by
  refine splitGap ?_ step271346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271348⟩, True.intro⟩, step271349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271350 : Forces 13 101 13 [1,3,0,10,7,9,5,0,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step271351 : Forces 13 101 13 [1,3,12,10,7,9,5,0,0,11,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step271352 : Forces 13 101 13 [1,3,0,10,7,9,5,12,0,11,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step271353 : Forces 13 101 13 [1,3,0,10,7,9,5,0,12,11,2,6] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step183592 : Forces 13 101 12 [1,3,0,10,7,9,5,0,0,11,2,6] [] Required := by
  refine splitGap ?_ step271350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271352⟩, step271353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115578 : Forces 13 101 11 [1,3,0,10,7,9,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step183588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183590⟩, step183591⟩, step183592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183593 : Forces 13 101 12 [1,3,0,0,7,9,5,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183594 : Forces 13 101 12 [1,3,11,0,7,9,5,10,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step271354 : Forces 13 101 13 [1,3,0,11,7,9,5,10,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271355 : Forces 13 101 13 [1,3,12,11,7,9,5,10,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271356 : Forces 13 101 13 [1,3,0,11,7,9,5,10,12,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step271357 : Forces 13 101 13 [1,3,0,11,7,9,5,10,0,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183595 : Forces 13 101 12 [1,3,0,11,7,9,5,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step271354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271356⟩, step271357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183596 : Forces 13 101 12 [1,3,0,0,7,9,5,10,11,0,2,6] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step183597 : Forces 13 101 12 [1,3,0,0,7,9,5,10,0,11,2,6] [] Required := by
  refine priced 9 [(1,p 0xb92940d1c318818c2),(2,p 0x992940b1c318818c2),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step115579 : Forces 13 101 11 [1,3,0,0,7,9,5,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step183593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183594⟩, step183595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183596⟩, step183597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183598 : Forces 13 101 12 [1,3,0,0,7,9,5,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183599 : Forces 13 101 12 [1,3,11,0,7,9,5,0,10,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step271358 : Forces 13 101 13 [1,3,0,11,7,9,5,0,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271359 : Forces 13 101 13 [1,3,12,11,7,9,5,0,10,0,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step271360 : Forces 13 101 13 [1,3,0,11,7,9,5,12,10,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step271361 : Forces 13 101 13 [1,3,0,11,7,9,5,0,10,12,2,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step183600 : Forces 13 101 12 [1,3,0,11,7,9,5,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step271358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271360⟩, True.intro⟩, step271361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183601 : Forces 13 101 12 [1,3,0,0,7,9,5,11,10,0,2,6] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step183602 : Forces 13 101 12 [1,3,0,0,7,9,5,0,10,11,2,6] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step115580 : Forces 13 101 11 [1,3,0,0,7,9,5,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step183598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183599⟩, step183600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183601⟩, True.intro⟩, step183602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115581 : Forces 13 101 11 [1,3,0,0,7,9,5,0,0,10,2,6] [] Required := by
  refine priced 10001 [(1667,p 0x2e990838b1c318818c2),(1666,p 0x26890838b1c318818c2),(1667,p 0x4c84202108)] ?_
  decide +kernel

theorem step62655 : Forces 13 101 10 [1,3,0,0,7,9,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115577⟩, step115578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115579⟩, step115580⟩, step115581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115582 : Forces 13 101 11 [1,3,0,0,7,0,5,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step115583 : Forces 13 101 11 [1,3,10,0,7,0,5,9,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step183603 : Forces 13 101 12 [1,3,0,10,7,0,5,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183604 : Forces 13 101 12 [1,3,11,10,7,0,5,9,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step271362 : Forces 13 101 13 [1,3,0,10,7,11,5,9,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271363 : Forces 13 101 13 [1,3,12,10,7,11,5,9,0,0,2,6] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step271364 : Forces 13 101 13 [1,3,0,10,7,11,5,9,12,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step271365 : Forces 13 101 13 [1,3,0,10,7,11,5,9,0,12,2,6] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step183605 : Forces 13 101 12 [1,3,0,10,7,11,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step271362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271364⟩, step271365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183606 : Forces 13 101 12 [1,3,0,10,7,0,5,9,11,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271366 : Forces 13 101 13 [1,3,0,10,7,0,5,9,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step271367 : Forces 13 101 13 [1,3,12,10,7,0,5,9,0,11,2,6] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step271368 : Forces 13 101 13 [1,3,0,10,7,12,5,9,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step271369 : Forces 13 101 13 [1,3,0,10,7,0,5,9,12,11,2,6] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step183607 : Forces 13 101 12 [1,3,0,10,7,0,5,9,0,11,2,6] [] Required := by
  refine splitGap ?_ step271366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271367⟩, True.intro⟩, True.intro⟩, step271368⟩, True.intro⟩, True.intro⟩, step271369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115584 : Forces 13 101 11 [1,3,0,10,7,0,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step183603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183604⟩, True.intro⟩, True.intro⟩, step183605⟩, True.intro⟩, True.intro⟩, step183606⟩, step183607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183608 : Forces 13 101 12 [1,3,0,0,7,10,5,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183609 : Forces 13 101 12 [1,3,11,0,7,10,5,9,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step271370 : Forces 13 101 13 [1,3,0,11,7,10,5,9,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271371 : Forces 13 101 13 [1,3,12,11,7,10,5,9,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271372 : Forces 13 101 13 [1,3,0,11,7,10,5,9,12,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step271373 : Forces 13 101 13 [1,3,0,11,7,10,5,9,0,12,2,6] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step183610 : Forces 13 101 12 [1,3,0,11,7,10,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step271370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271372⟩, step271373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271374 : Forces 13 101 13 [1,3,0,0,7,10,5,9,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271375 : Forces 13 101 13 [1,3,12,0,7,10,5,9,11,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271376 : Forces 13 101 13 [1,3,0,12,7,10,5,9,11,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step271377 : Forces 13 101 13 [1,3,0,0,7,10,5,9,11,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step183611 : Forces 13 101 12 [1,3,0,0,7,10,5,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step271374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271375⟩, step271376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183612 : Forces 13 101 12 [1,3,0,0,7,10,5,9,0,11,2,6] [] Required := by
  refine priced 9 [(1,p 0xb92940d1c318818c2),(2,p 0x992940b1c318818c2),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step115585 : Forces 13 101 11 [1,3,0,0,7,10,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step183608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183609⟩, step183610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183611⟩, step183612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183613 : Forces 13 101 12 [1,3,0,0,7,0,5,9,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step183614 : Forces 13 101 12 [1,3,11,0,7,0,5,9,10,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step183615 : Forces 13 101 12 [1,3,0,11,7,0,5,9,10,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271378 : Forces 13 101 13 [1,3,0,0,7,11,5,9,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271379 : Forces 13 101 13 [1,3,12,0,7,11,5,9,10,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271380 : Forces 13 101 13 [1,3,0,12,7,11,5,9,10,0,2,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step271381 : Forces 13 101 13 [1,3,0,0,7,11,5,9,10,12,2,6] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step183616 : Forces 13 101 12 [1,3,0,0,7,11,5,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step271378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271379⟩, step271380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183617 : Forces 13 101 12 [1,3,0,0,7,0,5,9,10,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115586 : Forces 13 101 11 [1,3,0,0,7,0,5,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step183613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183614⟩, step183615⟩, True.intro⟩, step183616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183618 : Forces 13 101 12 [1,3,0,0,7,0,5,9,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step183619 : Forces 13 101 12 [1,3,11,0,7,0,5,9,0,10,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step183620 : Forces 13 101 12 [1,3,0,11,7,0,5,9,0,10,2,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step183621 : Forces 13 101 12 [1,3,0,0,7,11,5,9,0,10,2,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step183622 : Forces 13 101 12 [1,3,0,0,7,0,5,9,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step115587 : Forces 13 101 11 [1,3,0,0,7,0,5,9,0,10,2,6] [] Required := by
  refine splitGap ?_ step183618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183619⟩, step183620⟩, True.intro⟩, step183621⟩, True.intro⟩, True.intro⟩, step183622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62656 : Forces 13 101 10 [1,3,0,0,7,0,5,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step115582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115583⟩, step115584⟩, True.intro⟩, step115585⟩, True.intro⟩, True.intro⟩, step115586⟩, step115587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115588 : Forces 13 101 11 [1,3,0,0,7,0,5,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step183623 : Forces 13 101 12 [1,3,10,0,7,0,5,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step183624 : Forces 13 101 12 [1,3,10,11,7,0,5,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step271382 : Forces 13 101 13 [1,3,10,0,7,11,5,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271383 : Forces 13 101 13 [1,3,10,12,7,11,5,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434465 : Forces 13 101 16 [1,3,10,0,7,11,5,12,9,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434466 : Forces 13 101 16 [1,3,10,15,7,11,5,12,9,0,2,6] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step434467 : Forces 13 101 16 [1,3,10,0,7,11,5,12,9,15,2,6] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step409296 : Forces 13 101 15 [1,3,10,0,7,11,5,12,9,0,2,6] [] Required := by
  refine splitGap ?_ step434465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359394 : Forces 13 101 14 [1,3,10,0,7,11,5,12,9,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409296
  decide +kernel

theorem step271384 : Forces 13 101 13 [1,3,10,0,7,11,5,12,9,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359394
  decide +kernel

theorem step271385 : Forces 13 101 13 [1,3,10,0,7,11,5,0,9,12,2,6] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step183625 : Forces 13 101 12 [1,3,10,0,7,11,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step271382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271384⟩, True.intro⟩, step271385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271386 : Forces 13 101 13 [1,3,10,0,7,0,5,11,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step271387 : Forces 13 101 13 [1,3,10,12,7,0,5,11,9,0,2,6] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step434468 : Forces 13 101 16 [1,3,10,0,7,12,5,11,9,0,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434469 : Forces 13 101 16 [1,3,10,15,7,12,5,11,9,0,2,6] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step434470 : Forces 13 101 16 [1,3,10,0,7,12,5,11,9,15,2,6] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step409297 : Forces 13 101 15 [1,3,10,0,7,12,5,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step434468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359395 : Forces 13 101 14 [1,3,10,0,7,12,5,11,9,0,2,6] [] Required := by
  refine advance 0 3 ?_ step409297
  decide +kernel

theorem step271388 : Forces 13 101 13 [1,3,10,0,7,12,5,11,9,0,2,6] [] Required := by
  refine advance 1 3 ?_ step359395
  decide +kernel

theorem step271389 : Forces 13 101 13 [1,3,10,0,7,0,5,11,9,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step183626 : Forces 13 101 12 [1,3,10,0,7,0,5,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step271386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271387⟩, True.intro⟩, step271388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183627 : Forces 13 101 12 [1,3,10,0,7,0,5,0,9,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115589 : Forces 13 101 11 [1,3,10,0,7,0,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183624⟩, True.intro⟩, step183625⟩, True.intro⟩, step183626⟩, True.intro⟩, step183627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183628 : Forces 13 101 12 [1,3,0,10,7,0,5,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step183629 : Forces 13 101 12 [1,3,11,10,7,0,5,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step271390 : Forces 13 101 13 [1,3,0,10,7,11,5,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271391 : Forces 13 101 13 [1,3,12,10,7,11,5,0,9,0,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271392 : Forces 13 101 13 [1,3,0,10,7,11,5,12,9,0,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step271393 : Forces 13 101 13 [1,3,0,10,7,11,5,0,9,12,2,6] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step183630 : Forces 13 101 12 [1,3,0,10,7,11,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step271390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271392⟩, True.intro⟩, step271393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183631 : Forces 13 101 12 [1,3,0,10,7,0,5,11,9,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271394 : Forces 13 101 13 [1,3,0,10,7,0,5,0,9,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step271395 : Forces 13 101 13 [1,3,12,10,7,0,5,0,9,11,2,6] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step271396 : Forces 13 101 13 [1,3,0,10,7,12,5,0,9,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step271397 : Forces 13 101 13 [1,3,0,10,7,0,5,12,9,11,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step183632 : Forces 13 101 12 [1,3,0,10,7,0,5,0,9,11,2,6] [] Required := by
  refine splitGap ?_ step271394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271395⟩, True.intro⟩, True.intro⟩, step271396⟩, True.intro⟩, step271397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115590 : Forces 13 101 11 [1,3,0,10,7,0,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183629⟩, True.intro⟩, True.intro⟩, step183630⟩, True.intro⟩, step183631⟩, True.intro⟩, step183632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183633 : Forces 13 101 12 [1,3,0,0,7,10,5,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183634 : Forces 13 101 12 [1,3,11,0,7,10,5,0,9,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step271398 : Forces 13 101 13 [1,3,0,11,7,10,5,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271399 : Forces 13 101 13 [1,3,12,11,7,10,5,0,9,0,2,6] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step271400 : Forces 13 101 13 [1,3,0,11,7,10,5,12,9,0,2,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step359396 : Forces 13 101 14 [1,3,0,11,7,10,5,0,9,12,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step359397 : Forces 13 101 14 [1,3,13,11,7,10,5,0,9,12,2,6] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step359398 : Forces 13 101 14 [1,3,0,11,7,10,5,13,9,12,2,6] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step271401 : Forces 13 101 13 [1,3,0,11,7,10,5,0,9,12,2,6] [] Required := by
  refine splitGap ?_ step359396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183635 : Forces 13 101 12 [1,3,0,11,7,10,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step271398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271400⟩, True.intro⟩, step271401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271402 : Forces 13 101 13 [1,3,0,0,7,10,5,11,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271403 : Forces 13 101 13 [1,3,12,0,7,10,5,11,9,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step271404 : Forces 13 101 13 [1,3,0,12,7,10,5,11,9,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x19314918a40c51c5a8c3c718838c2),(256,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step271405 : Forces 13 101 13 [1,3,0,0,7,10,5,11,9,12,2,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step183636 : Forces 13 101 12 [1,3,0,0,7,10,5,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step271402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271403⟩, step271404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183637 : Forces 13 101 12 [1,3,0,0,7,10,5,0,9,11,2,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step115591 : Forces 13 101 11 [1,3,0,0,7,10,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183634⟩, step183635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183636⟩, True.intro⟩, step183637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183638 : Forces 13 101 12 [1,3,0,0,7,0,5,10,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step183639 : Forces 13 101 12 [1,3,11,0,7,0,5,10,9,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step183640 : Forces 13 101 12 [1,3,0,11,7,0,5,10,9,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271406 : Forces 13 101 13 [1,3,0,0,7,11,5,10,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step271407 : Forces 13 101 13 [1,3,12,0,7,11,5,10,9,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271408 : Forces 13 101 13 [1,3,0,12,7,11,5,10,9,0,2,6] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step271409 : Forces 13 101 13 [1,3,0,0,7,11,5,10,9,12,2,6] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step183641 : Forces 13 101 12 [1,3,0,0,7,11,5,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step271406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271407⟩, step271408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183642 : Forces 13 101 12 [1,3,0,0,7,0,5,10,9,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115592 : Forces 13 101 11 [1,3,0,0,7,0,5,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step183638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183639⟩, step183640⟩, True.intro⟩, step183641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115593 : Forces 13 101 11 [1,3,0,0,7,0,5,0,9,10,2,6] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step62657 : Forces 13 101 10 [1,3,0,0,7,0,5,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step115588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115589⟩, step115590⟩, True.intro⟩, step115591⟩, True.intro⟩, step115592⟩, True.intro⟩, step115593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115594 : Forces 13 101 11 [1,3,0,0,7,0,5,0,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step115595 : Forces 13 101 11 [1,3,10,0,7,0,5,0,0,9,2,6] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step115596 : Forces 13 101 11 [1,3,0,10,7,0,5,0,0,9,2,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step115597 : Forces 13 101 11 [1,3,0,0,7,10,5,0,0,9,2,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step271410 : Forces 13 101 13 [1,3,0,0,7,0,5,10,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step271411 : Forces 13 101 13 [1,3,12,0,7,0,5,10,0,9,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step359399 : Forces 13 101 14 [1,3,0,12,7,0,5,10,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359400 : Forces 13 101 14 [1,3,13,12,7,0,5,10,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409298 : Forces 13 101 15 [1,3,0,12,7,13,5,10,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409299 : Forces 13 101 15 [1,3,14,12,7,13,5,10,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409300 : Forces 13 101 15 [1,3,0,12,7,13,5,10,14,9,2,6] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step359401 : Forces 13 101 14 [1,3,0,12,7,13,5,10,0,9,2,6] [] Required := by
  refine splitGap ?_ step409298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359402 : Forces 13 101 14 [1,3,0,12,7,0,5,10,13,9,2,6] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step271412 : Forces 13 101 13 [1,3,0,12,7,0,5,10,0,9,2,6] [] Required := by
  refine splitGap ?_ step359399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359400⟩, True.intro⟩, True.intro⟩, step359401⟩, True.intro⟩, True.intro⟩, step359402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271413 : Forces 13 101 13 [1,3,0,0,7,12,5,10,0,9,2,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step271414 : Forces 13 101 13 [1,3,0,0,7,0,5,10,12,9,2,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step183643 : Forces 13 101 12 [1,3,0,0,7,0,5,10,0,9,2,6] [] Required := by
  refine splitGap ?_ step271410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271411⟩, step271412⟩, True.intro⟩, step271413⟩, True.intro⟩, True.intro⟩, step271414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115598 : Forces 13 101 11 [1,3,0,0,7,0,5,10,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step183643
  decide +kernel

theorem step115599 : Forces 13 101 11 [1,3,0,0,7,0,5,0,10,9,2,6] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step62658 : Forces 13 101 10 [1,3,0,0,7,0,5,0,0,9,2,6] [] Required := by
  refine splitGap ?_ step115594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115595⟩, step115596⟩, True.intro⟩, step115597⟩, True.intro⟩, step115598⟩, step115599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29453 : Forces 13 101 9 [1,3,0,0,7,0,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step62652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62653⟩, step62654⟩, True.intro⟩, step62655⟩, True.intro⟩, step62656⟩, step62657⟩, step62658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13551 : Forces 13 101 8 [1,3,0,0,7,0,5,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29453
  decide +kernel

end Pure13L101
