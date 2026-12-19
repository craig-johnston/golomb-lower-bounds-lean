import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90209 : Forces 13 101 10 [1,7,0,0,6,0,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step153311 : Forces 13 101 11 [1,7,9,0,6,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step153312 : Forces 13 101 11 [1,7,9,10,6,0,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step153313 : Forces 13 101 11 [1,7,9,0,6,10,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step234604 : Forces 13 101 12 [1,7,9,0,6,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step234605 : Forces 13 101 12 [1,7,9,11,6,0,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step234606 : Forces 13 101 12 [1,7,9,0,6,11,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step329991 : Forces 13 101 13 [1,7,9,0,6,0,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step329992 : Forces 13 101 13 [1,7,9,12,6,0,10,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step395057 : Forces 13 101 14 [1,7,9,0,6,12,10,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395058 : Forces 13 101 14 [1,7,9,13,6,12,10,11,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step395059 : Forces 13 101 14 [1,7,9,0,6,12,10,11,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step329993 : Forces 13 101 13 [1,7,9,0,6,12,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329994 : Forces 13 101 13 [1,7,9,0,6,0,10,11,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234607 : Forces 13 101 12 [1,7,9,0,6,0,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329992⟩, True.intro⟩, step329993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234608 : Forces 13 101 12 [1,7,9,0,6,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153314 : Forces 13 101 11 [1,7,9,0,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234605⟩, True.intro⟩, step234606⟩, True.intro⟩, step234607⟩, True.intro⟩, step234608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234609 : Forces 13 101 12 [1,7,9,0,6,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step234610 : Forces 13 101 12 [1,7,9,11,6,0,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step234611 : Forces 13 101 12 [1,7,9,0,6,11,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step329995 : Forces 13 101 13 [1,7,9,0,6,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step329996 : Forces 13 101 13 [1,7,9,12,6,0,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step395060 : Forces 13 101 14 [1,7,9,0,6,12,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395061 : Forces 13 101 14 [1,7,9,13,6,12,11,10,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step395062 : Forces 13 101 14 [1,7,9,0,6,12,11,10,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step329997 : Forces 13 101 13 [1,7,9,0,6,12,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329998 : Forces 13 101 13 [1,7,9,0,6,0,11,10,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234612 : Forces 13 101 12 [1,7,9,0,6,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329996⟩, True.intro⟩, step329997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234613 : Forces 13 101 12 [1,7,9,0,6,0,0,10,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153315 : Forces 13 101 11 [1,7,9,0,6,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234610⟩, True.intro⟩, step234611⟩, step234612⟩, True.intro⟩, True.intro⟩, step234613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153316 : Forces 13 101 11 [1,7,9,0,6,0,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 8 11 17 ?_
  decide +kernel

theorem step90210 : Forces 13 101 10 [1,7,9,0,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153312⟩, True.intro⟩, step153313⟩, step153314⟩, step153315⟩, True.intro⟩, step153316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153317 : Forces 13 101 11 [1,7,0,9,6,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step234614 : Forces 13 101 12 [1,7,10,9,6,0,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step234615 : Forces 13 101 12 [1,7,10,9,6,11,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step329999 : Forces 13 101 13 [1,7,10,9,6,0,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330000 : Forces 13 101 13 [1,7,10,9,6,12,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step330001 : Forces 13 101 13 [1,7,10,9,6,0,11,12,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step330002 : Forces 13 101 13 [1,7,10,9,6,0,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234616 : Forces 13 101 12 [1,7,10,9,6,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330000⟩, True.intro⟩, step330001⟩, True.intro⟩, step330002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234617 : Forces 13 101 12 [1,7,10,9,6,0,0,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step234618 : Forces 13 101 12 [1,7,10,9,6,0,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153318 : Forces 13 101 11 [1,7,10,9,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234615⟩, step234616⟩, step234617⟩, True.intro⟩, step234618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234619 : Forces 13 101 12 [1,7,0,9,6,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234620 : Forces 13 101 12 [1,7,11,9,6,10,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step330003 : Forces 13 101 13 [1,7,0,9,6,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330004 : Forces 13 101 13 [1,7,12,9,6,10,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step330005 : Forces 13 101 13 [1,7,0,9,6,10,11,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step330006 : Forces 13 101 13 [1,7,0,9,6,10,11,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step234621 : Forces 13 101 12 [1,7,0,9,6,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330005⟩, True.intro⟩, step330006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234622 : Forces 13 101 12 [1,7,0,9,6,10,0,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step234623 : Forces 13 101 12 [1,7,0,9,6,10,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153319 : Forces 13 101 11 [1,7,0,9,6,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234621⟩, step234622⟩, True.intro⟩, step234623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234624 : Forces 13 101 12 [1,7,0,9,6,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step330007 : Forces 13 101 13 [1,7,11,9,6,0,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330008 : Forces 13 101 13 [1,7,11,9,6,12,10,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step330009 : Forces 13 101 13 [1,7,11,9,6,0,10,12,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step330010 : Forces 13 101 13 [1,7,11,9,6,0,10,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step234625 : Forces 13 101 12 [1,7,11,9,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330008⟩, True.intro⟩, step330009⟩, True.intro⟩, step330010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330011 : Forces 13 101 13 [1,7,0,9,6,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330012 : Forces 13 101 13 [1,7,12,9,6,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step330013 : Forces 13 101 13 [1,7,0,9,6,11,10,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step330014 : Forces 13 101 13 [1,7,0,9,6,11,10,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234626 : Forces 13 101 12 [1,7,0,9,6,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330013⟩, True.intro⟩, step330014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234627 : Forces 13 101 12 [1,7,0,9,6,0,10,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step234628 : Forces 13 101 12 [1,7,0,9,6,0,10,0,4,11,3,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step153320 : Forces 13 101 11 [1,7,0,9,6,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234625⟩, True.intro⟩, True.intro⟩, step234626⟩, True.intro⟩, step234627⟩, True.intro⟩, step234628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234629 : Forces 13 101 12 [1,7,0,9,6,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step330015 : Forces 13 101 13 [1,7,11,9,6,0,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step330016 : Forces 13 101 13 [1,7,11,9,6,12,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330017 : Forces 13 101 13 [1,7,11,9,6,0,12,10,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step330018 : Forces 13 101 13 [1,7,11,9,6,0,0,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step234630 : Forces 13 101 12 [1,7,11,9,6,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330016⟩, step330017⟩, True.intro⟩, True.intro⟩, step330018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330019 : Forces 13 101 13 [1,7,0,9,6,11,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330020 : Forces 13 101 13 [1,7,12,9,6,11,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step330021 : Forces 13 101 13 [1,7,0,9,6,11,12,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step330022 : Forces 13 101 13 [1,7,0,9,6,11,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234631 : Forces 13 101 12 [1,7,0,9,6,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330021⟩, True.intro⟩, True.intro⟩, step330022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330023 : Forces 13 101 13 [1,7,0,9,6,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330024 : Forces 13 101 13 [1,7,12,9,6,0,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step395063 : Forces 13 101 14 [1,7,0,9,6,12,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395064 : Forces 13 101 14 [1,7,13,9,6,12,11,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step395065 : Forces 13 101 14 [1,7,0,9,6,12,11,10,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330025 : Forces 13 101 13 [1,7,0,9,6,12,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330026 : Forces 13 101 13 [1,7,0,9,6,0,11,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step234632 : Forces 13 101 12 [1,7,0,9,6,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330024⟩, True.intro⟩, True.intro⟩, step330025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234633 : Forces 13 101 12 [1,7,0,9,6,0,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153321 : Forces 13 101 11 [1,7,0,9,6,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234630⟩, True.intro⟩, True.intro⟩, step234631⟩, step234632⟩, True.intro⟩, True.intro⟩, step234633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153322 : Forces 13 101 11 [1,7,0,9,6,0,0,0,4,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step90211 : Forces 13 101 10 [1,7,0,9,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153318⟩, True.intro⟩, True.intro⟩, step153319⟩, step153320⟩, step153321⟩, True.intro⟩, step153322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153323 : Forces 13 101 11 [1,7,0,0,6,9,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step234634 : Forces 13 101 12 [1,7,10,0,6,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step234635 : Forces 13 101 12 [1,7,10,11,6,9,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step330027 : Forces 13 101 13 [1,7,10,0,6,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330028 : Forces 13 101 13 [1,7,10,12,6,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step395066 : Forces 13 101 14 [1,7,10,0,6,9,11,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395067 : Forces 13 101 14 [1,7,10,13,6,9,11,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step395068 : Forces 13 101 14 [1,7,10,0,6,9,11,12,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step330029 : Forces 13 101 13 [1,7,10,0,6,9,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330030 : Forces 13 101 13 [1,7,10,0,6,9,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234636 : Forces 13 101 12 [1,7,10,0,6,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330029⟩, True.intro⟩, step330030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234637 : Forces 13 101 12 [1,7,10,0,6,9,0,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step234638 : Forces 13 101 12 [1,7,10,0,6,9,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153324 : Forces 13 101 11 [1,7,10,0,6,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234635⟩, True.intro⟩, True.intro⟩, step234636⟩, step234637⟩, True.intro⟩, step234638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234639 : Forces 13 101 12 [1,7,0,10,6,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step330031 : Forces 13 101 13 [1,7,11,10,6,9,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step330032 : Forces 13 101 13 [1,7,11,10,6,9,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step330033 : Forces 13 101 13 [1,7,11,10,6,9,0,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330034 : Forces 13 101 13 [1,7,11,10,6,9,0,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234640 : Forces 13 101 12 [1,7,11,10,6,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330032⟩, step330033⟩, True.intro⟩, step330034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330035 : Forces 13 101 13 [1,7,0,10,6,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330036 : Forces 13 101 13 [1,7,12,10,6,9,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step330037 : Forces 13 101 13 [1,7,0,10,6,9,11,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330038 : Forces 13 101 13 [1,7,0,10,6,9,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234641 : Forces 13 101 12 [1,7,0,10,6,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330037⟩, True.intro⟩, step330038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234642 : Forces 13 101 12 [1,7,0,10,6,9,0,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step234643 : Forces 13 101 12 [1,7,0,10,6,9,0,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step153325 : Forces 13 101 11 [1,7,0,10,6,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234641⟩, step234642⟩, True.intro⟩, step234643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234644 : Forces 13 101 12 [1,7,0,0,6,9,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step234645 : Forces 13 101 12 [1,7,11,0,6,9,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step330039 : Forces 13 101 13 [1,7,0,11,6,9,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330040 : Forces 13 101 13 [1,7,12,11,6,9,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step330041 : Forces 13 101 13 [1,7,0,11,6,9,10,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step330042 : Forces 13 101 13 [1,7,0,11,6,9,10,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234646 : Forces 13 101 12 [1,7,0,11,6,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330041⟩, True.intro⟩, step330042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234647 : Forces 13 101 12 [1,7,0,0,6,9,10,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step234648 : Forces 13 101 12 [1,7,0,0,6,9,10,0,4,11,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step153326 : Forces 13 101 11 [1,7,0,0,6,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234645⟩, step234646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234647⟩, True.intro⟩, step234648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234649 : Forces 13 101 12 [1,7,0,0,6,9,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step330043 : Forces 13 101 13 [1,7,11,0,6,9,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330044 : Forces 13 101 13 [1,7,11,12,6,9,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step395069 : Forces 13 101 14 [1,7,11,0,6,9,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395070 : Forces 13 101 14 [1,7,11,13,6,9,12,10,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step395071 : Forces 13 101 14 [1,7,11,0,6,9,12,10,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step330045 : Forces 13 101 13 [1,7,11,0,6,9,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330046 : Forces 13 101 13 [1,7,11,0,6,9,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234650 : Forces 13 101 12 [1,7,11,0,6,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330044⟩, True.intro⟩, True.intro⟩, step330045⟩, True.intro⟩, True.intro⟩, step330046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330047 : Forces 13 101 13 [1,7,0,11,6,9,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step395072 : Forces 13 101 14 [1,7,12,11,6,9,0,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step395073 : Forces 13 101 14 [1,7,12,11,6,9,13,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step395074 : Forces 13 101 14 [1,7,12,11,6,9,0,10,4,13,3,2] [] Required := by
  refine collision 0 3 8 11 20 ?_
  decide +kernel

theorem step330048 : Forces 13 101 13 [1,7,12,11,6,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395073⟩, True.intro⟩, True.intro⟩, step395074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330049 : Forces 13 101 13 [1,7,0,11,6,9,12,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step330050 : Forces 13 101 13 [1,7,0,11,6,9,0,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234651 : Forces 13 101 12 [1,7,0,11,6,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330049⟩, True.intro⟩, True.intro⟩, step330050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330051 : Forces 13 101 13 [1,7,0,0,6,9,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330052 : Forces 13 101 13 [1,7,12,0,6,9,11,10,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step395075 : Forces 13 101 14 [1,7,0,12,6,9,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395076 : Forces 13 101 14 [1,7,13,12,6,9,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step395077 : Forces 13 101 14 [1,7,0,12,6,9,11,10,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step330053 : Forces 13 101 13 [1,7,0,12,6,9,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330054 : Forces 13 101 13 [1,7,0,0,6,9,11,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234652 : Forces 13 101 12 [1,7,0,0,6,9,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330052⟩, step330053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234653 : Forces 13 101 12 [1,7,0,0,6,9,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153327 : Forces 13 101 11 [1,7,0,0,6,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234650⟩, step234651⟩, True.intro⟩, True.intro⟩, step234652⟩, True.intro⟩, True.intro⟩, step234653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153328 : Forces 13 101 11 [1,7,0,0,6,9,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90212 : Forces 13 101 10 [1,7,0,0,6,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153324⟩, step153325⟩, True.intro⟩, True.intro⟩, step153326⟩, step153327⟩, True.intro⟩, step153328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153329 : Forces 13 101 11 [1,7,0,0,6,0,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step234654 : Forces 13 101 12 [1,7,10,0,6,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step234655 : Forces 13 101 12 [1,7,10,11,6,0,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step234656 : Forces 13 101 12 [1,7,10,0,6,11,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step330055 : Forces 13 101 13 [1,7,10,0,6,0,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step330056 : Forces 13 101 13 [1,7,10,12,6,0,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step330057 : Forces 13 101 13 [1,7,10,0,6,12,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step330058 : Forces 13 101 13 [1,7,10,0,6,0,9,11,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234657 : Forces 13 101 12 [1,7,10,0,6,0,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330056⟩, True.intro⟩, step330057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234658 : Forces 13 101 12 [1,7,10,0,6,0,9,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153330 : Forces 13 101 11 [1,7,10,0,6,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234655⟩, True.intro⟩, step234656⟩, True.intro⟩, step234657⟩, True.intro⟩, step234658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234659 : Forces 13 101 12 [1,7,0,10,6,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step330059 : Forces 13 101 13 [1,7,11,10,6,0,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330060 : Forces 13 101 13 [1,7,11,10,6,12,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step330061 : Forces 13 101 13 [1,7,11,10,6,0,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330062 : Forces 13 101 13 [1,7,11,10,6,0,9,0,4,12,3,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step234660 : Forces 13 101 12 [1,7,11,10,6,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330060⟩, True.intro⟩, step330061⟩, True.intro⟩, step330062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330063 : Forces 13 101 13 [1,7,0,10,6,11,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330064 : Forces 13 101 13 [1,7,12,10,6,11,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step330065 : Forces 13 101 13 [1,7,0,10,6,11,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330066 : Forces 13 101 13 [1,7,0,10,6,11,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234661 : Forces 13 101 12 [1,7,0,10,6,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330065⟩, True.intro⟩, step330066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330067 : Forces 13 101 13 [1,7,0,10,6,0,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330068 : Forces 13 101 13 [1,7,12,10,6,0,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step395078 : Forces 13 101 14 [1,7,0,10,6,12,9,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395079 : Forces 13 101 14 [1,7,13,10,6,12,9,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step395080 : Forces 13 101 14 [1,7,0,10,6,12,9,11,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330069 : Forces 13 101 13 [1,7,0,10,6,12,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330070 : Forces 13 101 13 [1,7,0,10,6,0,9,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234662 : Forces 13 101 12 [1,7,0,10,6,0,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330068⟩, True.intro⟩, True.intro⟩, step330069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234663 : Forces 13 101 12 [1,7,0,10,6,0,9,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step153331 : Forces 13 101 11 [1,7,0,10,6,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234660⟩, True.intro⟩, True.intro⟩, step234661⟩, True.intro⟩, step234662⟩, True.intro⟩, step234663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234664 : Forces 13 101 12 [1,7,0,0,6,10,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step234665 : Forces 13 101 12 [1,7,11,0,6,10,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step330071 : Forces 13 101 13 [1,7,0,11,6,10,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330072 : Forces 13 101 13 [1,7,12,11,6,10,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step330073 : Forces 13 101 13 [1,7,0,11,6,10,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step330074 : Forces 13 101 13 [1,7,0,11,6,10,9,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234666 : Forces 13 101 12 [1,7,0,11,6,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330073⟩, True.intro⟩, step330074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330075 : Forces 13 101 13 [1,7,0,0,6,10,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330076 : Forces 13 101 13 [1,7,12,0,6,10,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step395081 : Forces 13 101 14 [1,7,0,12,6,10,9,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395082 : Forces 13 101 14 [1,7,13,12,6,10,9,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step395083 : Forces 13 101 14 [1,7,0,12,6,10,9,11,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step330077 : Forces 13 101 13 [1,7,0,12,6,10,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330078 : Forces 13 101 13 [1,7,0,0,6,10,9,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234667 : Forces 13 101 12 [1,7,0,0,6,10,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330076⟩, step330077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234668 : Forces 13 101 12 [1,7,0,0,6,10,9,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153332 : Forces 13 101 11 [1,7,0,0,6,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234665⟩, step234666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234667⟩, True.intro⟩, step234668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234669 : Forces 13 101 12 [1,7,0,0,6,0,9,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step234670 : Forces 13 101 12 [1,7,11,0,6,0,9,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step330079 : Forces 13 101 13 [1,7,0,11,6,0,9,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330080 : Forces 13 101 13 [1,7,12,11,6,0,9,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step395084 : Forces 13 101 14 [1,7,0,11,6,12,9,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395085 : Forces 13 101 14 [1,7,13,11,6,12,9,10,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step395086 : Forces 13 101 14 [1,7,0,11,6,12,9,10,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step330081 : Forces 13 101 13 [1,7,0,11,6,12,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330082 : Forces 13 101 13 [1,7,0,11,6,0,9,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234671 : Forces 13 101 12 [1,7,0,11,6,0,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330080⟩, True.intro⟩, True.intro⟩, step330081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330083 : Forces 13 101 13 [1,7,0,0,6,11,9,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330084 : Forces 13 101 13 [1,7,12,0,6,11,9,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step395087 : Forces 13 101 14 [1,7,0,12,6,11,9,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395088 : Forces 13 101 14 [1,7,13,12,6,11,9,10,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step395089 : Forces 13 101 14 [1,7,0,12,6,11,9,10,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step330085 : Forces 13 101 13 [1,7,0,12,6,11,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330086 : Forces 13 101 13 [1,7,0,0,6,11,9,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234672 : Forces 13 101 12 [1,7,0,0,6,11,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330084⟩, step330085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234673 : Forces 13 101 12 [1,7,0,0,6,0,9,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153333 : Forces 13 101 11 [1,7,0,0,6,0,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234670⟩, step234671⟩, True.intro⟩, step234672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153334 : Forces 13 101 11 [1,7,0,0,6,0,9,0,4,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step90213 : Forces 13 101 10 [1,7,0,0,6,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153330⟩, step153331⟩, True.intro⟩, step153332⟩, True.intro⟩, step153333⟩, True.intro⟩, step153334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153335 : Forces 13 101 11 [1,7,0,0,6,0,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step234674 : Forces 13 101 12 [1,7,10,0,6,0,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step234675 : Forces 13 101 12 [1,7,10,11,6,0,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step234676 : Forces 13 101 12 [1,7,10,0,6,11,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step330087 : Forces 13 101 13 [1,7,10,0,6,0,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step330088 : Forces 13 101 13 [1,7,10,12,6,0,11,9,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step330089 : Forces 13 101 13 [1,7,10,0,6,12,11,9,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step330090 : Forces 13 101 13 [1,7,10,0,6,0,11,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234677 : Forces 13 101 12 [1,7,10,0,6,0,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330088⟩, True.intro⟩, step330089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234678 : Forces 13 101 12 [1,7,10,0,6,0,0,9,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153336 : Forces 13 101 11 [1,7,10,0,6,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234675⟩, True.intro⟩, step234676⟩, step234677⟩, True.intro⟩, True.intro⟩, step234678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234679 : Forces 13 101 12 [1,7,0,10,6,0,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step330091 : Forces 13 101 13 [1,7,11,10,6,0,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step330092 : Forces 13 101 13 [1,7,11,10,6,12,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330093 : Forces 13 101 13 [1,7,11,10,6,0,12,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step330094 : Forces 13 101 13 [1,7,11,10,6,0,0,9,4,12,3,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step234680 : Forces 13 101 12 [1,7,11,10,6,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330092⟩, step330093⟩, True.intro⟩, True.intro⟩, step330094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330095 : Forces 13 101 13 [1,7,0,10,6,11,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428654 : Forces 13 101 15 [1,7,12,10,6,11,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428655 : Forces 13 101 15 [1,7,12,10,6,11,14,9,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428656 : Forces 13 101 15 [1,7,12,10,6,11,0,9,4,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step395090 : Forces 13 101 14 [1,7,12,10,6,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428655⟩, True.intro⟩, True.intro⟩, step428656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330096 : Forces 13 101 13 [1,7,12,10,6,11,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395090
  decide +kernel

theorem step428657 : Forces 13 101 15 [1,7,0,10,6,11,12,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428658 : Forces 13 101 15 [1,7,14,10,6,11,12,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step428659 : Forces 13 101 15 [1,7,0,10,6,11,12,9,4,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step395091 : Forces 13 101 14 [1,7,0,10,6,11,12,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330097 : Forces 13 101 13 [1,7,0,10,6,11,12,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395091
  decide +kernel

theorem step330098 : Forces 13 101 13 [1,7,0,10,6,11,0,9,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234681 : Forces 13 101 12 [1,7,0,10,6,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330097⟩, True.intro⟩, True.intro⟩, step330098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330099 : Forces 13 101 13 [1,7,0,10,6,0,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330100 : Forces 13 101 13 [1,7,12,10,6,0,11,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step428660 : Forces 13 101 15 [1,7,0,10,6,12,11,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428661 : Forces 13 101 15 [1,7,14,10,6,12,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step428662 : Forces 13 101 15 [1,7,0,10,6,12,11,9,4,14,3,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step395092 : Forces 13 101 14 [1,7,0,10,6,12,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330101 : Forces 13 101 13 [1,7,0,10,6,12,11,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395092
  decide +kernel

theorem step330102 : Forces 13 101 13 [1,7,0,10,6,0,11,9,4,12,3,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step234682 : Forces 13 101 12 [1,7,0,10,6,0,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330100⟩, True.intro⟩, True.intro⟩, step330101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234683 : Forces 13 101 12 [1,7,0,10,6,0,0,9,4,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step153337 : Forces 13 101 11 [1,7,0,10,6,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234680⟩, True.intro⟩, True.intro⟩, step234681⟩, step234682⟩, True.intro⟩, True.intro⟩, step234683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234684 : Forces 13 101 12 [1,7,0,0,6,10,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step330103 : Forces 13 101 13 [1,7,11,0,6,10,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330104 : Forces 13 101 13 [1,7,11,12,6,10,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step428663 : Forces 13 101 15 [1,7,11,0,6,10,12,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428664 : Forces 13 101 15 [1,7,11,14,6,10,12,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428665 : Forces 13 101 15 [1,7,11,0,6,10,12,9,4,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step395093 : Forces 13 101 14 [1,7,11,0,6,10,12,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330105 : Forces 13 101 13 [1,7,11,0,6,10,12,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395093
  decide +kernel

theorem step330106 : Forces 13 101 13 [1,7,11,0,6,10,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step234685 : Forces 13 101 12 [1,7,11,0,6,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330104⟩, True.intro⟩, True.intro⟩, step330105⟩, True.intro⟩, True.intro⟩, step330106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330107 : Forces 13 101 13 [1,7,0,11,6,10,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428666 : Forces 13 101 15 [1,7,12,11,6,10,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428667 : Forces 13 101 15 [1,7,12,11,6,10,14,9,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428668 : Forces 13 101 15 [1,7,12,11,6,10,0,9,4,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step395094 : Forces 13 101 14 [1,7,12,11,6,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428667⟩, True.intro⟩, True.intro⟩, step428668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330108 : Forces 13 101 13 [1,7,12,11,6,10,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395094
  decide +kernel

theorem step428669 : Forces 13 101 15 [1,7,0,11,6,10,12,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428670 : Forces 13 101 15 [1,7,14,11,6,10,12,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428671 : Forces 13 101 15 [1,7,0,11,6,10,12,9,4,14,3,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step395095 : Forces 13 101 14 [1,7,0,11,6,10,12,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330109 : Forces 13 101 13 [1,7,0,11,6,10,12,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395095
  decide +kernel

theorem step330110 : Forces 13 101 13 [1,7,0,11,6,10,0,9,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234686 : Forces 13 101 12 [1,7,0,11,6,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330109⟩, True.intro⟩, True.intro⟩, step330110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330111 : Forces 13 101 13 [1,7,0,0,6,10,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330112 : Forces 13 101 13 [1,7,12,0,6,10,11,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step428672 : Forces 13 101 15 [1,7,0,12,6,10,11,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428673 : Forces 13 101 15 [1,7,14,12,6,10,11,9,4,0,3,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step428674 : Forces 13 101 15 [1,7,0,12,6,10,11,9,4,14,3,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step395096 : Forces 13 101 14 [1,7,0,12,6,10,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330113 : Forces 13 101 13 [1,7,0,12,6,10,11,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395096
  decide +kernel

theorem step330114 : Forces 13 101 13 [1,7,0,0,6,10,11,9,4,12,3,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step234687 : Forces 13 101 12 [1,7,0,0,6,10,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330112⟩, step330113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234688 : Forces 13 101 12 [1,7,0,0,6,10,0,9,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153338 : Forces 13 101 11 [1,7,0,0,6,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234685⟩, step234686⟩, True.intro⟩, True.intro⟩, step234687⟩, True.intro⟩, True.intro⟩, step234688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234689 : Forces 13 101 12 [1,7,0,0,6,0,10,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step234690 : Forces 13 101 12 [1,7,11,0,6,0,10,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step330115 : Forces 13 101 13 [1,7,0,11,6,0,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330116 : Forces 13 101 13 [1,7,12,11,6,0,10,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step428675 : Forces 13 101 15 [1,7,0,11,6,12,10,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428676 : Forces 13 101 15 [1,7,14,11,6,12,10,9,4,0,3,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step428677 : Forces 13 101 15 [1,7,0,11,6,12,10,9,4,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step395097 : Forces 13 101 14 [1,7,0,11,6,12,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330117 : Forces 13 101 13 [1,7,0,11,6,12,10,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395097
  decide +kernel

theorem step330118 : Forces 13 101 13 [1,7,0,11,6,0,10,9,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234691 : Forces 13 101 12 [1,7,0,11,6,0,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330116⟩, True.intro⟩, True.intro⟩, step330117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330119 : Forces 13 101 13 [1,7,0,0,6,11,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330120 : Forces 13 101 13 [1,7,12,0,6,11,10,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step428678 : Forces 13 101 15 [1,7,0,12,6,11,10,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428679 : Forces 13 101 15 [1,7,14,12,6,11,10,9,4,0,3,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step428680 : Forces 13 101 15 [1,7,0,12,6,11,10,9,4,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step395098 : Forces 13 101 14 [1,7,0,12,6,11,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330121 : Forces 13 101 13 [1,7,0,12,6,11,10,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395098
  decide +kernel

theorem step330122 : Forces 13 101 13 [1,7,0,0,6,11,10,9,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234692 : Forces 13 101 12 [1,7,0,0,6,11,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330120⟩, step330121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234693 : Forces 13 101 12 [1,7,0,0,6,0,10,9,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step153339 : Forces 13 101 11 [1,7,0,0,6,0,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234690⟩, step234691⟩, True.intro⟩, step234692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153340 : Forces 13 101 11 [1,7,0,0,6,0,0,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90214 : Forces 13 101 10 [1,7,0,0,6,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153336⟩, step153337⟩, True.intro⟩, step153338⟩, step153339⟩, True.intro⟩, True.intro⟩, step153340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90215 : Forces 13 101 10 [1,7,0,0,6,0,0,0,4,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step43376 : Forces 13 101 9 [1,7,0,0,6,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90210⟩, step90211⟩, True.intro⟩, step90212⟩, step90213⟩, step90214⟩, True.intro⟩, step90215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19376 : Forces 13 101 8 [1,7,0,0,6,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step43376
  decide +kernel

end Pure13L101
