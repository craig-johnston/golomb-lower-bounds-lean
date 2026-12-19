import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step56560 : Forces 13 101 10 [1,5,8,0,2,0,0,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step56561 : Forces 13 101 10 [1,5,8,9,2,0,0,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step56562 : Forces 13 101 10 [1,5,8,0,2,9,0,0,0,0,3,4] [] Required := by
  refine priced 9998 [(769,p 0x32cae990730839478c41862083102),(3846,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step108619 : Forces 13 101 11 [1,5,8,0,2,0,9,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step108620 : Forces 13 101 11 [1,5,8,10,2,0,9,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step108621 : Forces 13 101 11 [1,5,8,0,2,10,9,0,0,0,3,4] [] Required := by
  refine priced 10000 [(909,p 0x19653250710830841478c41852082902),(4546,p 0xaa64210)] ?_
  decide +kernel

theorem step175163 : Forces 13 101 12 [1,5,8,0,2,0,9,10,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175164 : Forces 13 101 12 [1,5,8,11,2,0,9,10,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step175165 : Forces 13 101 12 [1,5,8,0,2,11,9,10,0,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263209 : Forces 13 101 13 [1,5,8,0,2,0,9,10,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263210 : Forces 13 101 13 [1,5,8,12,2,0,9,10,11,0,3,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step263211 : Forces 13 101 13 [1,5,8,0,2,12,9,10,11,0,3,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step263212 : Forces 13 101 13 [1,5,8,0,2,0,9,10,11,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175166 : Forces 13 101 12 [1,5,8,0,2,0,9,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step263209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263210⟩, True.intro⟩, step263211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175167 : Forces 13 101 12 [1,5,8,0,2,0,9,10,0,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step108622 : Forces 13 101 11 [1,5,8,0,2,0,9,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step175163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175164⟩, True.intro⟩, step175165⟩, True.intro⟩, True.intro⟩, step175166⟩, step175167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175168 : Forces 13 101 12 [1,5,8,0,2,0,9,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175169 : Forces 13 101 12 [1,5,8,11,2,0,9,0,10,0,3,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175170 : Forces 13 101 12 [1,5,8,0,2,11,9,0,10,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263213 : Forces 13 101 13 [1,5,8,0,2,0,9,11,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263214 : Forces 13 101 13 [1,5,8,12,2,0,9,11,10,0,3,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step263215 : Forces 13 101 13 [1,5,8,0,2,12,9,11,10,0,3,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step444803 : Forces 13 101 17 [1,5,8,0,2,0,9,11,10,12,3,4] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444804 : Forces 13 101 17 [1,5,8,16,2,0,9,11,10,12,3,4] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step444805 : Forces 13 101 17 [1,5,8,0,2,16,9,11,10,12,3,4] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step433068 : Forces 13 101 16 [1,5,8,0,2,0,9,11,10,12,3,4] [] Required := by
  refine splitGap ?_ step444803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444804⟩, True.intro⟩, step444805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406119 : Forces 13 101 15 [1,5,8,0,2,0,9,11,10,12,3,4] [] Required := by
  refine advance 9 11 ?_ step433068
  decide +kernel

theorem step353519 : Forces 13 101 14 [1,5,8,0,2,0,9,11,10,12,3,4] [] Required := by
  refine advance 0 3 ?_ step406119
  decide +kernel

theorem step263216 : Forces 13 101 13 [1,5,8,0,2,0,9,11,10,12,3,4] [] Required := by
  refine advance 1 3 ?_ step353519
  decide +kernel

theorem step175171 : Forces 13 101 12 [1,5,8,0,2,0,9,11,10,0,3,4] [] Required := by
  refine splitGap ?_ step263213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263214⟩, True.intro⟩, step263215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175172 : Forces 13 101 12 [1,5,8,0,2,0,9,0,10,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step108623 : Forces 13 101 11 [1,5,8,0,2,0,9,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step175168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175169⟩, True.intro⟩, step175170⟩, True.intro⟩, step175171⟩, True.intro⟩, step175172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108624 : Forces 13 101 11 [1,5,8,0,2,0,9,0,0,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step56563 : Forces 13 101 10 [1,5,8,0,2,0,9,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step108619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108620⟩, True.intro⟩, step108621⟩, True.intro⟩, step108622⟩, step108623⟩, step108624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108625 : Forces 13 101 11 [1,5,8,0,2,0,0,9,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step108626 : Forces 13 101 11 [1,5,8,10,2,0,0,9,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step108627 : Forces 13 101 11 [1,5,8,0,2,10,0,9,0,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x1964a4a0990730839468c41852082902),(3,p 0x5c94a439ce),(3,p 0x94a439ce)] ?_
  decide +kernel

theorem step175173 : Forces 13 101 12 [1,5,8,0,2,0,10,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175174 : Forces 13 101 12 [1,5,8,11,2,0,10,9,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step175175 : Forces 13 101 12 [1,5,8,0,2,11,10,9,0,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263217 : Forces 13 101 13 [1,5,8,0,2,0,10,9,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263218 : Forces 13 101 13 [1,5,8,12,2,0,10,9,11,0,3,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step263219 : Forces 13 101 13 [1,5,8,0,2,12,10,9,11,0,3,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step263220 : Forces 13 101 13 [1,5,8,0,2,0,10,9,11,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175176 : Forces 13 101 12 [1,5,8,0,2,0,10,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step263217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263218⟩, True.intro⟩, step263219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175177 : Forces 13 101 12 [1,5,8,0,2,0,10,9,0,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step108628 : Forces 13 101 11 [1,5,8,0,2,0,10,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step175173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175174⟩, True.intro⟩, step175175⟩, True.intro⟩, True.intro⟩, step175176⟩, step175177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175178 : Forces 13 101 12 [1,5,8,0,2,0,0,9,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step175179 : Forces 13 101 12 [1,5,8,11,2,0,0,9,10,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step175180 : Forces 13 101 12 [1,5,8,0,2,11,0,9,10,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263221 : Forces 13 101 13 [1,5,8,0,2,0,11,9,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263222 : Forces 13 101 13 [1,5,8,12,2,0,11,9,10,0,3,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step263223 : Forces 13 101 13 [1,5,8,0,2,12,11,9,10,0,3,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step263224 : Forces 13 101 13 [1,5,8,0,2,0,11,9,10,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step175181 : Forces 13 101 12 [1,5,8,0,2,0,11,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step263221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263222⟩, True.intro⟩, step263223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175182 : Forces 13 101 12 [1,5,8,0,2,0,0,9,10,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step108629 : Forces 13 101 11 [1,5,8,0,2,0,0,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step175178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175179⟩, True.intro⟩, step175180⟩, step175181⟩, True.intro⟩, True.intro⟩, step175182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108630 : Forces 13 101 11 [1,5,8,0,2,0,0,9,0,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step56564 : Forces 13 101 10 [1,5,8,0,2,0,0,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step108625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108626⟩, True.intro⟩, step108627⟩, step108628⟩, True.intro⟩, step108629⟩, step108630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108631 : Forces 13 101 11 [1,5,8,0,2,0,0,0,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step108632 : Forces 13 101 11 [1,5,8,10,2,0,0,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step108633 : Forces 13 101 11 [1,5,8,0,2,10,0,0,9,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step175183 : Forces 13 101 12 [1,5,8,0,2,0,10,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175184 : Forces 13 101 12 [1,5,8,11,2,0,10,0,9,0,3,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175185 : Forces 13 101 12 [1,5,8,0,2,11,10,0,9,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263225 : Forces 13 101 13 [1,5,8,0,2,0,10,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263226 : Forces 13 101 13 [1,5,8,12,2,0,10,11,9,0,3,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step263227 : Forces 13 101 13 [1,5,8,0,2,12,10,11,9,0,3,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step263228 : Forces 13 101 13 [1,5,8,0,2,0,10,11,9,12,3,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step175186 : Forces 13 101 12 [1,5,8,0,2,0,10,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step263225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263226⟩, True.intro⟩, step263227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175187 : Forces 13 101 12 [1,5,8,0,2,0,10,0,9,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step108634 : Forces 13 101 11 [1,5,8,0,2,0,10,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step175183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175184⟩, True.intro⟩, step175185⟩, True.intro⟩, step175186⟩, True.intro⟩, step175187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175188 : Forces 13 101 12 [1,5,8,0,2,0,0,10,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step175189 : Forces 13 101 12 [1,5,8,11,2,0,0,10,9,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step175190 : Forces 13 101 12 [1,5,8,0,2,11,0,10,9,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263229 : Forces 13 101 13 [1,5,8,0,2,0,11,10,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263230 : Forces 13 101 13 [1,5,8,12,2,0,11,10,9,0,3,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step263231 : Forces 13 101 13 [1,5,8,0,2,12,11,10,9,0,3,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step263232 : Forces 13 101 13 [1,5,8,0,2,0,11,10,9,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step175191 : Forces 13 101 12 [1,5,8,0,2,0,11,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step263229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263230⟩, True.intro⟩, step263231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175192 : Forces 13 101 12 [1,5,8,0,2,0,0,10,9,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step108635 : Forces 13 101 11 [1,5,8,0,2,0,0,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step175188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175189⟩, True.intro⟩, step175190⟩, step175191⟩, True.intro⟩, True.intro⟩, step175192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108636 : Forces 13 101 11 [1,5,8,0,2,0,0,0,9,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step56565 : Forces 13 101 10 [1,5,8,0,2,0,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step108631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108632⟩, True.intro⟩, step108633⟩, step108634⟩, step108635⟩, True.intro⟩, step108636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56566 : Forces 13 101 10 [1,5,8,0,2,0,0,0,0,9,3,4] [] Required := by
  refine priced 2 [(1,p 0x1544f3463142908)] ?_
  decide +kernel

theorem step25656 : Forces 13 101 9 [1,5,8,0,2,0,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step56560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56561⟩, True.intro⟩, step56562⟩, step56563⟩, step56564⟩, step56565⟩, step56566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25657 : Forces 13 101 9 [1,5,0,8,2,0,0,0,0,0,3,4] [] Required := by
  refine priced 10003 [(400,p 0x6596534c8314418834518828c2),(400,p 0x6595d344831439882c518828c2),(267,p 0x6595d344731439882c518828c2),(533,p 0xba689e318c)] ?_
  decide +kernel

theorem step56567 : Forces 13 101 10 [1,5,0,0,2,8,0,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step56568 : Forces 13 101 10 [1,5,9,0,2,8,0,0,0,0,3,4] [] Required := by
  refine priced 9998 [(769,p 0x32cae990730839478c41862083102),(3846,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step56569 : Forces 13 101 10 [1,5,0,9,2,8,0,0,0,0,3,4] [] Required := by
  refine priced 9997 [(392,p 0x32cb2992730839441c834618830c2),(392,p 0x32cae990730739439c834518828c2),(196,p 0x32ca6890730739439c82c418820c2),(1961,p 0x2a9a239ce),(196,p 0x294a2239ce)] ?_
  decide +kernel

theorem step175193 : Forces 13 101 12 [1,5,0,0,2,8,9,0,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step175194 : Forces 13 101 12 [1,5,11,0,2,8,9,0,0,0,3,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step175195 : Forces 13 101 12 [1,5,0,11,2,8,9,0,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xcb2a928388418420a34518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step263233 : Forces 13 101 13 [1,5,0,0,2,8,9,11,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step263234 : Forces 13 101 13 [1,5,12,0,2,8,9,11,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step263235 : Forces 13 101 13 [1,5,0,12,2,8,9,11,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step353520 : Forces 13 101 14 [1,5,0,0,2,8,9,11,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353521 : Forces 13 101 14 [1,5,13,0,2,8,9,11,12,0,3,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step353522 : Forces 13 101 14 [1,5,0,13,2,8,9,11,12,0,3,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step353523 : Forces 13 101 14 [1,5,0,0,2,8,9,11,12,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263236 : Forces 13 101 13 [1,5,0,0,2,8,9,11,12,0,3,4] [] Required := by
  refine splitGap ?_ step353520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353521⟩, step353522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263237 : Forces 13 101 13 [1,5,0,0,2,8,9,11,0,12,3,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step175196 : Forces 13 101 12 [1,5,0,0,2,8,9,11,0,0,3,4] [] Required := by
  refine splitGap ?_ step263233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263234⟩, step263235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263236⟩, step263237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263238 : Forces 13 101 13 [1,5,0,0,2,8,9,0,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step263239 : Forces 13 101 13 [1,5,12,0,2,8,9,0,11,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step263240 : Forces 13 101 13 [1,5,0,12,2,8,9,0,11,0,3,4] [] Required := by
  refine priced 10004 [(455,p 0xc98a499290712830941442083c618830c2),(1363,p 0x19294926420e1c318818c2)] ?_
  decide +kernel

theorem step353524 : Forces 13 101 14 [1,5,0,0,2,8,9,12,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353525 : Forces 13 101 14 [1,5,13,0,2,8,9,12,11,0,3,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step353526 : Forces 13 101 14 [1,5,0,13,2,8,9,12,11,0,3,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step353527 : Forces 13 101 14 [1,5,0,0,2,8,9,12,11,13,3,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step263241 : Forces 13 101 13 [1,5,0,0,2,8,9,12,11,0,3,4] [] Required := by
  refine splitGap ?_ step353524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353525⟩, step353526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263242 : Forces 13 101 13 [1,5,0,0,2,8,9,0,11,12,3,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step175197 : Forces 13 101 12 [1,5,0,0,2,8,9,0,11,0,3,4] [] Required := by
  refine splitGap ?_ step263238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263239⟩, step263240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263241⟩, True.intro⟩, step263242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175198 : Forces 13 101 12 [1,5,0,0,2,8,9,0,0,11,3,4] [] Required := by
  refine priced 10001 [(1429,p 0x2e990838d1c318818c2),(1428,p 0x26990838b1c318818c2),(1429,p 0x1321081618c6)] ?_
  decide +kernel

theorem step108637 : Forces 13 101 11 [1,5,0,0,2,8,9,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step175193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175194⟩, step175195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175196⟩, step175197⟩, step175198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56570 : Forces 13 101 10 [1,5,0,0,2,8,9,0,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step108637
  decide +kernel

theorem step175199 : Forces 13 101 12 [1,5,0,0,2,8,0,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263243 : Forces 13 101 13 [1,5,11,0,2,8,0,9,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step263244 : Forces 13 101 13 [1,5,11,12,2,8,0,9,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step353528 : Forces 13 101 14 [1,5,11,0,2,8,12,9,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step353529 : Forces 13 101 14 [1,5,11,13,2,8,12,9,0,0,3,4] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step353530 : Forces 13 101 14 [1,5,11,0,2,8,12,9,13,0,3,4] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step353531 : Forces 13 101 14 [1,5,11,0,2,8,12,9,0,13,3,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step263245 : Forces 13 101 13 [1,5,11,0,2,8,12,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step353528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353530⟩, step353531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353532 : Forces 13 101 14 [1,5,11,0,2,8,0,9,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353533 : Forces 13 101 14 [1,5,11,13,2,8,0,9,12,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step353534 : Forces 13 101 14 [1,5,11,0,2,8,13,9,12,0,3,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step353535 : Forces 13 101 14 [1,5,11,0,2,8,0,9,12,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263246 : Forces 13 101 13 [1,5,11,0,2,8,0,9,12,0,3,4] [] Required := by
  refine splitGap ?_ step353532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353533⟩, True.intro⟩, True.intro⟩, step353534⟩, True.intro⟩, True.intro⟩, step353535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353536 : Forces 13 101 14 [1,5,11,0,2,8,0,9,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step353537 : Forces 13 101 14 [1,5,11,13,2,8,0,9,0,12,3,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step353538 : Forces 13 101 14 [1,5,11,0,2,8,13,9,0,12,3,4] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step406120 : Forces 13 101 15 [1,5,11,0,2,8,0,9,13,12,3,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406121 : Forces 13 101 15 [1,5,11,14,2,8,0,9,13,12,3,4] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step406122 : Forces 13 101 15 [1,5,11,0,2,8,14,9,13,12,3,4] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step353539 : Forces 13 101 14 [1,5,11,0,2,8,0,9,13,12,3,4] [] Required := by
  refine splitGap ?_ step406120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406121⟩, True.intro⟩, True.intro⟩, step406122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263247 : Forces 13 101 13 [1,5,11,0,2,8,0,9,0,12,3,4] [] Required := by
  refine splitGap ?_ step353536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353537⟩, True.intro⟩, True.intro⟩, step353538⟩, True.intro⟩, step353539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175200 : Forces 13 101 12 [1,5,11,0,2,8,0,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step263243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263244⟩, True.intro⟩, True.intro⟩, step263245⟩, True.intro⟩, step263246⟩, step263247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175201 : Forces 13 101 12 [1,5,0,11,2,8,0,9,0,0,3,4] [] Required := by
  refine priced 9997 [(500,p 0x1964c4a0a92730939441c834618830c2),(333,p 0x1964c4a0990730839439c834618830c2),(1000,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step263248 : Forces 13 101 13 [1,5,0,0,2,8,11,9,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step263249 : Forces 13 101 13 [1,5,12,0,2,8,11,9,0,0,3,4] [] Required := by
  refine priced 9999 [(370,p 0xcb26250252712930949488e41862083102),(2223,p 0x194c94a02908)] ?_
  decide +kernel

theorem step263250 : Forces 13 101 13 [1,5,0,12,2,8,11,9,0,0,3,4] [] Required := by
  refine priced 10005 [(556,p 0x65931281493894984a4a34618830c2),(1111,p 0xca64a501c318818c2),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step263251 : Forces 13 101 13 [1,5,0,0,2,8,11,9,12,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step263252 : Forces 13 101 13 [1,5,0,0,2,8,11,9,0,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step175202 : Forces 13 101 12 [1,5,0,0,2,8,11,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step263248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263249⟩, step263250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263251⟩, step263252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263253 : Forces 13 101 13 [1,5,0,0,2,8,0,9,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step353540 : Forces 13 101 14 [1,5,12,0,2,8,0,9,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353541 : Forces 13 101 14 [1,5,12,13,2,8,0,9,11,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step406123 : Forces 13 101 15 [1,5,12,0,2,8,13,9,11,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406124 : Forces 13 101 15 [1,5,12,14,2,8,13,9,11,0,3,4] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step406125 : Forces 13 101 15 [1,5,12,0,2,8,13,9,11,14,3,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step353542 : Forces 13 101 14 [1,5,12,0,2,8,13,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step406123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353543 : Forces 13 101 14 [1,5,12,0,2,8,0,9,11,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263254 : Forces 13 101 13 [1,5,12,0,2,8,0,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step353540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353541⟩, True.intro⟩, True.intro⟩, step353542⟩, True.intro⟩, True.intro⟩, step353543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263255 : Forces 13 101 13 [1,5,0,12,2,8,0,9,11,0,3,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step263256 : Forces 13 101 13 [1,5,0,0,2,8,12,9,11,0,3,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step353544 : Forces 13 101 14 [1,5,0,0,2,8,0,9,11,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353545 : Forces 13 101 14 [1,5,13,0,2,8,0,9,11,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step353546 : Forces 13 101 14 [1,5,0,13,2,8,0,9,11,12,3,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step353547 : Forces 13 101 14 [1,5,0,0,2,8,13,9,11,12,3,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step263257 : Forces 13 101 13 [1,5,0,0,2,8,0,9,11,12,3,4] [] Required := by
  refine splitGap ?_ step353544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353545⟩, step353546⟩, True.intro⟩, True.intro⟩, step353547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175203 : Forces 13 101 12 [1,5,0,0,2,8,0,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step263253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263254⟩, step263255⟩, True.intro⟩, True.intro⟩, step263256⟩, True.intro⟩, True.intro⟩, step263257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263258 : Forces 13 101 13 [1,5,0,0,2,8,0,9,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263259 : Forces 13 101 13 [1,5,12,0,2,8,0,9,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step263260 : Forces 13 101 13 [1,5,0,12,2,8,0,9,0,11,3,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step353548 : Forces 13 101 14 [1,5,0,0,2,8,12,9,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step353549 : Forces 13 101 14 [1,5,13,0,2,8,12,9,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353550 : Forces 13 101 14 [1,5,0,13,2,8,12,9,0,11,3,4] [] Required := by
  refine priced 10000 [(3333,p 0x264a501c318818c2),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step353551 : Forces 13 101 14 [1,5,0,0,2,8,12,9,13,11,3,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step263261 : Forces 13 101 13 [1,5,0,0,2,8,12,9,0,11,3,4] [] Required := by
  refine splitGap ?_ step353548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353549⟩, step353550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353552 : Forces 13 101 14 [1,5,0,0,2,8,0,9,12,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353553 : Forces 13 101 14 [1,5,13,0,2,8,0,9,12,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353554 : Forces 13 101 14 [1,5,0,13,2,8,0,9,12,11,3,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step353555 : Forces 13 101 14 [1,5,0,0,2,8,13,9,12,11,3,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step263262 : Forces 13 101 13 [1,5,0,0,2,8,0,9,12,11,3,4] [] Required := by
  refine splitGap ?_ step353552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353553⟩, step353554⟩, True.intro⟩, True.intro⟩, step353555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175204 : Forces 13 101 12 [1,5,0,0,2,8,0,9,0,11,3,4] [] Required := by
  refine splitGap ?_ step263258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263259⟩, step263260⟩, True.intro⟩, True.intro⟩, step263261⟩, True.intro⟩, step263262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108638 : Forces 13 101 11 [1,5,0,0,2,8,0,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step175199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175200⟩, step175201⟩, True.intro⟩, True.intro⟩, step175202⟩, True.intro⟩, step175203⟩, step175204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56571 : Forces 13 101 10 [1,5,0,0,2,8,0,9,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step108638
  decide +kernel

theorem step175205 : Forces 13 101 12 [1,5,0,0,2,8,0,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step263263 : Forces 13 101 13 [1,5,11,0,2,8,0,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step263264 : Forces 13 101 13 [1,5,11,12,2,8,0,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step353556 : Forces 13 101 14 [1,5,11,0,2,8,12,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353557 : Forces 13 101 14 [1,5,11,13,2,8,12,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step353558 : Forces 13 101 14 [1,5,11,0,2,8,12,13,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step353559 : Forces 13 101 14 [1,5,11,0,2,8,12,0,9,13,3,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step263265 : Forces 13 101 13 [1,5,11,0,2,8,12,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step353556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353558⟩, True.intro⟩, step353559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353560 : Forces 13 101 14 [1,5,11,0,2,8,0,12,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353561 : Forces 13 101 14 [1,5,11,13,2,8,0,12,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step353562 : Forces 13 101 14 [1,5,11,0,2,8,13,12,9,0,3,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step353563 : Forces 13 101 14 [1,5,11,0,2,8,0,12,9,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263266 : Forces 13 101 13 [1,5,11,0,2,8,0,12,9,0,3,4] [] Required := by
  refine splitGap ?_ step353560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353561⟩, True.intro⟩, True.intro⟩, step353562⟩, True.intro⟩, True.intro⟩, step353563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263267 : Forces 13 101 13 [1,5,11,0,2,8,0,0,9,12,3,4] [] Required := by
  refine priced 10001 [(1429,p 0x9a239cc1ce51a2906),(1428,p 0x2678e73073942908)] ?_
  decide +kernel

theorem step175206 : Forces 13 101 12 [1,5,11,0,2,8,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step263263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263264⟩, True.intro⟩, True.intro⟩, step263265⟩, step263266⟩, True.intro⟩, step263267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175207 : Forces 13 101 12 [1,5,0,11,2,8,0,0,9,0,3,4] [] Required := by
  refine priced 9998 [(588,p 0x19314932992730939439c834618830c2),(294,p 0x1931492e990730839439c834518828c2),(1177,p 0x2d4a2239ce)] ?_
  decide +kernel

theorem step263268 : Forces 13 101 13 [1,5,0,0,2,8,11,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step353564 : Forces 13 101 14 [1,5,12,0,2,8,11,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353565 : Forces 13 101 14 [1,5,12,13,2,8,11,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step406126 : Forces 13 101 15 [1,5,12,0,2,8,11,13,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406127 : Forces 13 101 15 [1,5,12,14,2,8,11,13,9,0,3,4] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step406128 : Forces 13 101 15 [1,5,12,0,2,8,11,13,9,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step353566 : Forces 13 101 14 [1,5,12,0,2,8,11,13,9,0,3,4] [] Required := by
  refine splitGap ?_ step406126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353567 : Forces 13 101 14 [1,5,12,0,2,8,11,0,9,13,3,4] [] Required := by
  refine priced 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] ?_
  decide +kernel

theorem step263269 : Forces 13 101 13 [1,5,12,0,2,8,11,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step353564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353566⟩, True.intro⟩, step353567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353568 : Forces 13 101 14 [1,5,0,12,2,8,11,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353569 : Forces 13 101 14 [1,5,13,12,2,8,11,0,9,0,3,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step353570 : Forces 13 101 14 [1,5,0,12,2,8,11,13,9,0,3,4] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step353571 : Forces 13 101 14 [1,5,0,12,2,8,11,0,9,13,3,4] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step263270 : Forces 13 101 13 [1,5,0,12,2,8,11,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step353568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353570⟩, True.intro⟩, step353571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263271 : Forces 13 101 13 [1,5,0,0,2,8,11,12,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step263272 : Forces 13 101 13 [1,5,0,0,2,8,11,0,9,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step175208 : Forces 13 101 12 [1,5,0,0,2,8,11,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step263268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263269⟩, step263270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263271⟩, True.intro⟩, step263272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263273 : Forces 13 101 13 [1,5,0,0,2,8,0,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step353572 : Forces 13 101 14 [1,5,12,0,2,8,0,11,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353573 : Forces 13 101 14 [1,5,12,13,2,8,0,11,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step406129 : Forces 13 101 15 [1,5,12,0,2,8,13,11,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406130 : Forces 13 101 15 [1,5,12,14,2,8,13,11,9,0,3,4] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step406131 : Forces 13 101 15 [1,5,12,0,2,8,13,11,9,14,3,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step353574 : Forces 13 101 14 [1,5,12,0,2,8,13,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step406129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353575 : Forces 13 101 14 [1,5,12,0,2,8,0,11,9,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263274 : Forces 13 101 13 [1,5,12,0,2,8,0,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step353572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353573⟩, True.intro⟩, True.intro⟩, step353574⟩, True.intro⟩, True.intro⟩, step353575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263275 : Forces 13 101 13 [1,5,0,12,2,8,0,11,9,0,3,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730939439c834618830c2),(1667,p 0xa52839ce)] ?_
  decide +kernel

theorem step263276 : Forces 13 101 13 [1,5,0,0,2,8,12,11,9,0,3,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step353576 : Forces 13 101 14 [1,5,0,0,2,8,0,11,9,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353577 : Forces 13 101 14 [1,5,13,0,2,8,0,11,9,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step353578 : Forces 13 101 14 [1,5,0,13,2,8,0,11,9,12,3,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step353579 : Forces 13 101 14 [1,5,0,0,2,8,13,11,9,12,3,4] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step263277 : Forces 13 101 13 [1,5,0,0,2,8,0,11,9,12,3,4] [] Required := by
  refine splitGap ?_ step353576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353577⟩, step353578⟩, True.intro⟩, True.intro⟩, step353579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175209 : Forces 13 101 12 [1,5,0,0,2,8,0,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step263273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263274⟩, step263275⟩, True.intro⟩, True.intro⟩, step263276⟩, True.intro⟩, True.intro⟩, step263277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175210 : Forces 13 101 12 [1,5,0,0,2,8,0,0,9,11,3,4] [] Required := by
  refine priced 4 [(1,p 0x4d11ce60e728d24318818c2)] ?_
  decide +kernel

theorem step108639 : Forces 13 101 11 [1,5,0,0,2,8,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step175205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175206⟩, step175207⟩, True.intro⟩, True.intro⟩, step175208⟩, step175209⟩, True.intro⟩, step175210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56572 : Forces 13 101 10 [1,5,0,0,2,8,0,0,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step108639
  decide +kernel

theorem step56573 : Forces 13 101 10 [1,5,0,0,2,8,0,0,0,9,3,4] [] Required := by
  refine priced 40 [(1,p 0x1965320e610728f34618830c2),(7,p 0x174d11ce60e728d1c318818c2),(1,p 0x9a278e730b1c318818c2),(1,p 0x2688e738b1c318818c2),(1,p 0x4d11ce71618c6)] ?_
  decide +kernel

theorem step25658 : Forces 13 101 9 [1,5,0,0,2,8,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step56567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56568⟩, step56569⟩, True.intro⟩, True.intro⟩, step56570⟩, step56571⟩, step56572⟩, step56573⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
