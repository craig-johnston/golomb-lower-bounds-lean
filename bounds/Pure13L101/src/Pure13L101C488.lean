import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step61478 : Forces 13 101 10 [1,5,0,0,8,0,0,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step114216 : Forces 13 101 11 [1,5,9,0,8,0,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step114217 : Forces 13 101 11 [1,5,9,10,8,0,0,0,2,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step182285 : Forces 13 101 12 [1,5,9,0,8,10,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step182286 : Forces 13 101 12 [1,5,9,11,8,10,0,0,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step269992 : Forces 13 101 13 [1,5,9,0,8,10,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269993 : Forces 13 101 13 [1,5,9,12,8,10,11,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step269994 : Forces 13 101 13 [1,5,9,0,8,10,11,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269995 : Forces 13 101 13 [1,5,9,0,8,10,11,0,2,12,4,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step182287 : Forces 13 101 12 [1,5,9,0,8,10,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step269992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269994⟩, True.intro⟩, step269995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269996 : Forces 13 101 13 [1,5,9,0,8,10,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step269997 : Forces 13 101 13 [1,5,9,12,8,10,0,11,2,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939839ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step445186 : Forces 13 101 17 [1,5,9,0,8,10,12,11,2,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445187 : Forces 13 101 17 [1,5,9,16,8,10,12,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step445188 : Forces 13 101 17 [1,5,9,0,8,10,12,11,2,16,4,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step434192 : Forces 13 101 16 [1,5,9,0,8,10,12,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step445186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408871 : Forces 13 101 15 [1,5,9,0,8,10,12,11,2,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434192
  decide +kernel

theorem step358745 : Forces 13 101 14 [1,5,9,0,8,10,12,11,2,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408871
  decide +kernel

theorem step269998 : Forces 13 101 13 [1,5,9,0,8,10,12,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358745
  decide +kernel

theorem step269999 : Forces 13 101 13 [1,5,9,0,8,10,0,11,2,12,4,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step182288 : Forces 13 101 12 [1,5,9,0,8,10,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step269996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269997⟩, True.intro⟩, True.intro⟩, step269998⟩, True.intro⟩, True.intro⟩, step269999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182289 : Forces 13 101 12 [1,5,9,0,8,10,0,0,2,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step114218 : Forces 13 101 11 [1,5,9,0,8,10,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182286⟩, True.intro⟩, True.intro⟩, step182287⟩, step182288⟩, True.intro⟩, step182289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182290 : Forces 13 101 12 [1,5,9,0,8,0,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182291 : Forces 13 101 12 [1,5,9,11,8,0,10,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step270000 : Forces 13 101 13 [1,5,9,0,8,11,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270001 : Forces 13 101 13 [1,5,9,12,8,11,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step270002 : Forces 13 101 13 [1,5,9,0,8,11,10,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270003 : Forces 13 101 13 [1,5,9,0,8,11,10,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182292 : Forces 13 101 12 [1,5,9,0,8,11,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270002⟩, True.intro⟩, step270003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270004 : Forces 13 101 13 [1,5,9,0,8,0,10,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270005 : Forces 13 101 13 [1,5,9,12,8,0,10,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step445189 : Forces 13 101 17 [1,5,9,0,8,12,10,11,2,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445190 : Forces 13 101 17 [1,5,9,16,8,12,10,11,2,0,4,3] [] Required := by
  refine collision 2 5 5 8 33 ?_
  decide +kernel

theorem step445191 : Forces 13 101 17 [1,5,9,0,8,12,10,11,2,16,4,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step434193 : Forces 13 101 16 [1,5,9,0,8,12,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step445189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408872 : Forces 13 101 15 [1,5,9,0,8,12,10,11,2,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434193
  decide +kernel

theorem step358746 : Forces 13 101 14 [1,5,9,0,8,12,10,11,2,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408872
  decide +kernel

theorem step270006 : Forces 13 101 13 [1,5,9,0,8,12,10,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358746
  decide +kernel

theorem step270007 : Forces 13 101 13 [1,5,9,0,8,0,10,11,2,12,4,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step182293 : Forces 13 101 12 [1,5,9,0,8,0,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270005⟩, True.intro⟩, step270006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182294 : Forces 13 101 12 [1,5,9,0,8,0,10,0,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114219 : Forces 13 101 11 [1,5,9,0,8,0,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182291⟩, True.intro⟩, step182292⟩, True.intro⟩, step182293⟩, True.intro⟩, step182294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182295 : Forces 13 101 12 [1,5,9,0,8,0,0,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step182296 : Forces 13 101 12 [1,5,9,11,8,0,0,10,2,0,4,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a4133c63143188),(5556,p 0x1e318c)] ?_
  decide +kernel

theorem step358747 : Forces 13 101 14 [1,5,9,0,8,11,0,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step358748 : Forces 13 101 14 [1,5,9,13,8,11,0,10,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step445192 : Forces 13 101 17 [1,5,9,0,8,11,13,10,2,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445193 : Forces 13 101 17 [1,5,9,16,8,11,13,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step445194 : Forces 13 101 17 [1,5,9,0,8,11,13,10,2,16,4,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step434194 : Forces 13 101 16 [1,5,9,0,8,11,13,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step445192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408873 : Forces 13 101 15 [1,5,9,0,8,11,13,10,2,0,4,3] [] Required := by
  refine advance 0 3 ?_ step434194
  decide +kernel

theorem step358749 : Forces 13 101 14 [1,5,9,0,8,11,13,10,2,0,4,3] [] Required := by
  refine advance 1 3 ?_ step408873
  decide +kernel

theorem step358750 : Forces 13 101 14 [1,5,9,0,8,11,0,10,2,13,4,3] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step270008 : Forces 13 101 13 [1,5,9,0,8,11,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358748⟩, True.intro⟩, True.intro⟩, step358749⟩, True.intro⟩, True.intro⟩, step358750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182297 : Forces 13 101 12 [1,5,9,0,8,11,0,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270008
  decide +kernel

theorem step358751 : Forces 13 101 14 [1,5,9,0,8,0,11,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step358752 : Forces 13 101 14 [1,5,9,13,8,0,11,10,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step358753 : Forces 13 101 14 [1,5,9,0,8,13,11,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step358754 : Forces 13 101 14 [1,5,9,0,8,0,11,10,2,13,4,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step270009 : Forces 13 101 13 [1,5,9,0,8,0,11,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358752⟩, True.intro⟩, step358753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182298 : Forces 13 101 12 [1,5,9,0,8,0,11,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270009
  decide +kernel

theorem step182299 : Forces 13 101 12 [1,5,9,0,8,0,0,10,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114220 : Forces 13 101 11 [1,5,9,0,8,0,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182296⟩, True.intro⟩, step182297⟩, step182298⟩, True.intro⟩, True.intro⟩, step182299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114221 : Forces 13 101 11 [1,5,9,0,8,0,0,0,2,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step61479 : Forces 13 101 10 [1,5,9,0,8,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114217⟩, True.intro⟩, step114218⟩, step114219⟩, step114220⟩, True.intro⟩, step114221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114222 : Forces 13 101 11 [1,5,0,9,8,0,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step114223 : Forces 13 101 11 [1,5,10,9,8,0,0,0,2,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step182300 : Forces 13 101 12 [1,5,0,9,8,10,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step182301 : Forces 13 101 12 [1,5,11,9,8,10,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step270010 : Forces 13 101 13 [1,5,0,9,8,10,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270011 : Forces 13 101 13 [1,5,12,9,8,10,11,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step358755 : Forces 13 101 14 [1,5,0,9,8,10,11,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358756 : Forces 13 101 14 [1,5,13,9,8,10,11,12,2,0,4,3] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step358757 : Forces 13 101 14 [1,5,0,9,8,10,11,12,2,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step270012 : Forces 13 101 13 [1,5,0,9,8,10,11,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270013 : Forces 13 101 13 [1,5,0,9,8,10,11,0,2,12,4,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step182302 : Forces 13 101 12 [1,5,0,9,8,10,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270012⟩, True.intro⟩, step270013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270014 : Forces 13 101 13 [1,5,0,9,8,10,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step270015 : Forces 13 101 13 [1,5,12,9,8,10,0,11,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step408874 : Forces 13 101 15 [1,5,0,9,8,10,12,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408875 : Forces 13 101 15 [1,5,14,9,8,10,12,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step408876 : Forces 13 101 15 [1,5,0,9,8,10,12,11,2,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step358758 : Forces 13 101 14 [1,5,0,9,8,10,12,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270016 : Forces 13 101 13 [1,5,0,9,8,10,12,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358758
  decide +kernel

theorem step270017 : Forces 13 101 13 [1,5,0,9,8,10,0,11,2,12,4,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step182303 : Forces 13 101 12 [1,5,0,9,8,10,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270016⟩, True.intro⟩, True.intro⟩, step270017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182304 : Forces 13 101 12 [1,5,0,9,8,10,0,0,2,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step114224 : Forces 13 101 11 [1,5,0,9,8,10,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182302⟩, step182303⟩, True.intro⟩, step182304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182305 : Forces 13 101 12 [1,5,0,9,8,0,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step182306 : Forces 13 101 12 [1,5,11,9,8,0,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step270018 : Forces 13 101 13 [1,5,0,9,8,11,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270019 : Forces 13 101 13 [1,5,12,9,8,11,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step358759 : Forces 13 101 14 [1,5,0,9,8,11,10,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358760 : Forces 13 101 14 [1,5,13,9,8,11,10,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step358761 : Forces 13 101 14 [1,5,0,9,8,11,10,12,2,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step270020 : Forces 13 101 13 [1,5,0,9,8,11,10,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270021 : Forces 13 101 13 [1,5,0,9,8,11,10,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182307 : Forces 13 101 12 [1,5,0,9,8,11,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270020⟩, True.intro⟩, step270021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270022 : Forces 13 101 13 [1,5,0,9,8,0,10,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step270023 : Forces 13 101 13 [1,5,12,9,8,0,10,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step408877 : Forces 13 101 15 [1,5,0,9,8,12,10,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408878 : Forces 13 101 15 [1,5,14,9,8,12,10,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step408879 : Forces 13 101 15 [1,5,0,9,8,12,10,11,2,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step358762 : Forces 13 101 14 [1,5,0,9,8,12,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270024 : Forces 13 101 13 [1,5,0,9,8,12,10,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358762
  decide +kernel

theorem step270025 : Forces 13 101 13 [1,5,0,9,8,0,10,11,2,12,4,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step182308 : Forces 13 101 12 [1,5,0,9,8,0,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270023⟩, True.intro⟩, True.intro⟩, step270024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182309 : Forces 13 101 12 [1,5,0,9,8,0,10,0,2,11,4,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step114225 : Forces 13 101 11 [1,5,0,9,8,0,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182306⟩, True.intro⟩, True.intro⟩, step182307⟩, True.intro⟩, step182308⟩, True.intro⟩, step182309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182310 : Forces 13 101 12 [1,5,0,9,8,0,0,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step182311 : Forces 13 101 12 [1,5,11,9,8,0,0,10,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step358763 : Forces 13 101 14 [1,5,0,9,8,11,0,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358764 : Forces 13 101 14 [1,5,13,9,8,11,0,10,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step408880 : Forces 13 101 15 [1,5,0,9,8,11,13,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408881 : Forces 13 101 15 [1,5,14,9,8,11,13,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step408882 : Forces 13 101 15 [1,5,0,9,8,11,13,10,2,14,4,3] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step358765 : Forces 13 101 14 [1,5,0,9,8,11,13,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358766 : Forces 13 101 14 [1,5,0,9,8,11,0,10,2,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step270026 : Forces 13 101 13 [1,5,0,9,8,11,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358765⟩, True.intro⟩, True.intro⟩, step358766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182312 : Forces 13 101 12 [1,5,0,9,8,11,0,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270026
  decide +kernel

theorem step358767 : Forces 13 101 14 [1,5,0,9,8,0,11,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step358768 : Forces 13 101 14 [1,5,13,9,8,0,11,10,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c73143188)] ?_
  decide +kernel

theorem step358769 : Forces 13 101 14 [1,5,0,9,8,13,11,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step358770 : Forces 13 101 14 [1,5,0,9,8,0,11,10,2,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step270027 : Forces 13 101 13 [1,5,0,9,8,0,11,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358768⟩, True.intro⟩, True.intro⟩, step358769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182313 : Forces 13 101 12 [1,5,0,9,8,0,11,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270027
  decide +kernel

theorem step182314 : Forces 13 101 12 [1,5,0,9,8,0,0,10,2,11,4,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step114226 : Forces 13 101 11 [1,5,0,9,8,0,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182311⟩, True.intro⟩, True.intro⟩, step182312⟩, step182313⟩, True.intro⟩, True.intro⟩, step182314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114227 : Forces 13 101 11 [1,5,0,9,8,0,0,0,2,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step61480 : Forces 13 101 10 [1,5,0,9,8,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114223⟩, True.intro⟩, True.intro⟩, step114224⟩, step114225⟩, step114226⟩, True.intro⟩, step114227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114228 : Forces 13 101 11 [1,5,0,0,8,9,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step182315 : Forces 13 101 12 [1,5,10,0,8,9,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step270028 : Forces 13 101 13 [1,5,10,11,8,9,0,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step270029 : Forces 13 101 13 [1,5,10,11,8,9,12,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step270030 : Forces 13 101 13 [1,5,10,11,8,9,0,12,2,0,4,3] [] Required := by
  refine priced 9999 [(312,p 0xc98a48c520a92730939439c8),(313,p 0x64c5245a904c939839ca),(625,p 0x64c52452904c939839ca)] ?_
  decide +kernel

theorem step270031 : Forces 13 101 13 [1,5,10,11,8,9,0,0,2,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step182316 : Forces 13 101 12 [1,5,10,11,8,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270029⟩, step270030⟩, True.intro⟩, step270031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270032 : Forces 13 101 13 [1,5,10,0,8,9,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270033 : Forces 13 101 13 [1,5,10,12,8,9,11,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step358771 : Forces 13 101 14 [1,5,10,0,8,9,11,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358772 : Forces 13 101 14 [1,5,10,13,8,9,11,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step358773 : Forces 13 101 14 [1,5,10,0,8,9,11,12,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step270034 : Forces 13 101 13 [1,5,10,0,8,9,11,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270035 : Forces 13 101 13 [1,5,10,0,8,9,11,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182317 : Forces 13 101 12 [1,5,10,0,8,9,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270034⟩, True.intro⟩, step270035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270036 : Forces 13 101 13 [1,5,10,0,8,9,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step270037 : Forces 13 101 13 [1,5,10,12,8,9,0,11,2,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step408883 : Forces 13 101 15 [1,5,10,0,8,9,12,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408884 : Forces 13 101 15 [1,5,10,14,8,9,12,11,2,0,4,3] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step408885 : Forces 13 101 15 [1,5,10,0,8,9,12,11,2,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358774 : Forces 13 101 14 [1,5,10,0,8,9,12,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270038 : Forces 13 101 13 [1,5,10,0,8,9,12,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358774
  decide +kernel

theorem step270039 : Forces 13 101 13 [1,5,10,0,8,9,0,11,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182318 : Forces 13 101 12 [1,5,10,0,8,9,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270037⟩, True.intro⟩, True.intro⟩, step270038⟩, True.intro⟩, True.intro⟩, step270039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182319 : Forces 13 101 12 [1,5,10,0,8,9,0,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114229 : Forces 13 101 11 [1,5,10,0,8,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182316⟩, True.intro⟩, True.intro⟩, step182317⟩, step182318⟩, True.intro⟩, step182319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182320 : Forces 13 101 12 [1,5,0,10,8,9,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step182321 : Forces 13 101 12 [1,5,11,10,8,9,0,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step270040 : Forces 13 101 13 [1,5,0,10,8,9,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270041 : Forces 13 101 13 [1,5,12,10,8,9,11,0,2,0,4,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step358775 : Forces 13 101 14 [1,5,0,10,8,9,11,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358776 : Forces 13 101 14 [1,5,13,10,8,9,11,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step358777 : Forces 13 101 14 [1,5,0,10,8,9,11,12,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step270042 : Forces 13 101 13 [1,5,0,10,8,9,11,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270043 : Forces 13 101 13 [1,5,0,10,8,9,11,0,2,12,4,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step182322 : Forces 13 101 12 [1,5,0,10,8,9,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270042⟩, True.intro⟩, step270043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270044 : Forces 13 101 13 [1,5,0,10,8,9,0,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step270045 : Forces 13 101 13 [1,5,12,10,8,9,0,11,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step408886 : Forces 13 101 15 [1,5,0,10,8,9,12,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408887 : Forces 13 101 15 [1,5,14,10,8,9,12,11,2,0,4,3] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step408888 : Forces 13 101 15 [1,5,0,10,8,9,12,11,2,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358778 : Forces 13 101 14 [1,5,0,10,8,9,12,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270046 : Forces 13 101 13 [1,5,0,10,8,9,12,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358778
  decide +kernel

theorem step270047 : Forces 13 101 13 [1,5,0,10,8,9,0,11,2,12,4,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step182323 : Forces 13 101 12 [1,5,0,10,8,9,0,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270046⟩, True.intro⟩, True.intro⟩, step270047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182324 : Forces 13 101 12 [1,5,0,10,8,9,0,0,2,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step114230 : Forces 13 101 11 [1,5,0,10,8,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182322⟩, step182323⟩, True.intro⟩, step182324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182325 : Forces 13 101 12 [1,5,0,0,8,9,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step182326 : Forces 13 101 12 [1,5,11,0,8,9,10,0,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step182327 : Forces 13 101 12 [1,5,0,11,8,9,10,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step270048 : Forces 13 101 13 [1,5,0,0,8,9,10,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270049 : Forces 13 101 13 [1,5,12,0,8,9,10,11,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step408889 : Forces 13 101 15 [1,5,0,12,8,9,10,11,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408890 : Forces 13 101 15 [1,5,14,12,8,9,10,11,2,0,4,3] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step408891 : Forces 13 101 15 [1,5,0,12,8,9,10,11,2,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step358779 : Forces 13 101 14 [1,5,0,12,8,9,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step408889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270050 : Forces 13 101 13 [1,5,0,12,8,9,10,11,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358779
  decide +kernel

theorem step270051 : Forces 13 101 13 [1,5,0,0,8,9,10,11,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182328 : Forces 13 101 12 [1,5,0,0,8,9,10,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270049⟩, step270050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182329 : Forces 13 101 12 [1,5,0,0,8,9,10,0,2,11,4,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step114231 : Forces 13 101 11 [1,5,0,0,8,9,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182326⟩, step182327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182328⟩, True.intro⟩, step182329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182330 : Forces 13 101 12 [1,5,0,0,8,9,0,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step182331 : Forces 13 101 12 [1,5,11,0,8,9,0,10,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step358780 : Forces 13 101 14 [1,5,0,11,8,9,0,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358781 : Forces 13 101 14 [1,5,13,11,8,9,0,10,2,0,4,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step408892 : Forces 13 101 15 [1,5,0,11,8,9,13,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408893 : Forces 13 101 15 [1,5,14,11,8,9,13,10,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step408894 : Forces 13 101 15 [1,5,0,11,8,9,13,10,2,14,4,3] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step358782 : Forces 13 101 14 [1,5,0,11,8,9,13,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358783 : Forces 13 101 14 [1,5,0,11,8,9,0,10,2,13,4,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step270052 : Forces 13 101 13 [1,5,0,11,8,9,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358782⟩, True.intro⟩, True.intro⟩, step358783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182332 : Forces 13 101 12 [1,5,0,11,8,9,0,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270052
  decide +kernel

theorem step358784 : Forces 13 101 14 [1,5,0,0,8,9,11,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step408895 : Forces 13 101 15 [1,5,13,0,8,9,11,10,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408896 : Forces 13 101 15 [1,5,13,14,8,9,11,10,2,0,4,3] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step408897 : Forces 13 101 15 [1,5,13,0,8,9,11,10,2,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step358785 : Forces 13 101 14 [1,5,13,0,8,9,11,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step408895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358786 : Forces 13 101 14 [1,5,0,13,8,9,11,10,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step358787 : Forces 13 101 14 [1,5,0,0,8,9,11,10,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step270053 : Forces 13 101 13 [1,5,0,0,8,9,11,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358785⟩, step358786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182333 : Forces 13 101 12 [1,5,0,0,8,9,11,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270053
  decide +kernel

theorem step182334 : Forces 13 101 12 [1,5,0,0,8,9,0,10,2,11,4,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step114232 : Forces 13 101 11 [1,5,0,0,8,9,0,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182331⟩, step182332⟩, True.intro⟩, True.intro⟩, step182333⟩, True.intro⟩, True.intro⟩, step182334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114233 : Forces 13 101 11 [1,5,0,0,8,9,0,0,2,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step61481 : Forces 13 101 10 [1,5,0,0,8,9,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114229⟩, step114230⟩, True.intro⟩, True.intro⟩, step114231⟩, step114232⟩, True.intro⟩, step114233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114234 : Forces 13 101 11 [1,5,0,0,8,0,9,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step182335 : Forces 13 101 12 [1,5,10,0,8,0,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step270054 : Forces 13 101 13 [1,5,10,11,8,0,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270055 : Forces 13 101 13 [1,5,10,11,8,12,9,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step270056 : Forces 13 101 13 [1,5,10,11,8,0,9,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step270057 : Forces 13 101 13 [1,5,10,11,8,0,9,0,2,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step182336 : Forces 13 101 12 [1,5,10,11,8,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270055⟩, True.intro⟩, step270056⟩, True.intro⟩, step270057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270058 : Forces 13 101 13 [1,5,10,0,8,11,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270059 : Forces 13 101 13 [1,5,10,12,8,11,9,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step358788 : Forces 13 101 14 [1,5,10,0,8,11,9,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358789 : Forces 13 101 14 [1,5,10,13,8,11,9,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358790 : Forces 13 101 14 [1,5,10,0,8,11,9,12,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step270060 : Forces 13 101 13 [1,5,10,0,8,11,9,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270061 : Forces 13 101 13 [1,5,10,0,8,11,9,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182337 : Forces 13 101 12 [1,5,10,0,8,11,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270060⟩, True.intro⟩, step270061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270062 : Forces 13 101 13 [1,5,10,0,8,0,9,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step270063 : Forces 13 101 13 [1,5,10,12,8,0,9,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step270064 : Forces 13 101 13 [1,5,10,0,8,12,9,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step270065 : Forces 13 101 13 [1,5,10,0,8,0,9,11,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182338 : Forces 13 101 12 [1,5,10,0,8,0,9,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270063⟩, True.intro⟩, step270064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182339 : Forces 13 101 12 [1,5,10,0,8,0,9,0,2,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step114235 : Forces 13 101 11 [1,5,10,0,8,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182336⟩, True.intro⟩, step182337⟩, True.intro⟩, step182338⟩, True.intro⟩, step182339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182340 : Forces 13 101 12 [1,5,0,10,8,0,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step270066 : Forces 13 101 13 [1,5,11,10,8,0,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270067 : Forces 13 101 13 [1,5,11,10,8,12,9,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step270068 : Forces 13 101 13 [1,5,11,10,8,0,9,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step270069 : Forces 13 101 13 [1,5,11,10,8,0,9,0,2,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step182341 : Forces 13 101 12 [1,5,11,10,8,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270067⟩, True.intro⟩, step270068⟩, True.intro⟩, step270069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270070 : Forces 13 101 13 [1,5,0,10,8,11,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step270071 : Forces 13 101 13 [1,5,12,10,8,11,9,0,2,0,4,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step358791 : Forces 13 101 14 [1,5,0,10,8,11,9,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358792 : Forces 13 101 14 [1,5,13,10,8,11,9,12,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358793 : Forces 13 101 14 [1,5,0,10,8,11,9,12,2,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step270072 : Forces 13 101 13 [1,5,0,10,8,11,9,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270073 : Forces 13 101 13 [1,5,0,10,8,11,9,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182342 : Forces 13 101 12 [1,5,0,10,8,11,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270072⟩, True.intro⟩, step270073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270074 : Forces 13 101 13 [1,5,0,10,8,0,9,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step270075 : Forces 13 101 13 [1,5,12,10,8,0,9,11,2,0,4,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step270076 : Forces 13 101 13 [1,5,0,10,8,12,9,11,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step270077 : Forces 13 101 13 [1,5,0,10,8,0,9,11,2,12,4,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step182343 : Forces 13 101 12 [1,5,0,10,8,0,9,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270075⟩, True.intro⟩, True.intro⟩, step270076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182344 : Forces 13 101 12 [1,5,0,10,8,0,9,0,2,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step114236 : Forces 13 101 11 [1,5,0,10,8,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182341⟩, True.intro⟩, True.intro⟩, step182342⟩, True.intro⟩, step182343⟩, True.intro⟩, step182344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182345 : Forces 13 101 12 [1,5,0,0,8,10,9,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step270078 : Forces 13 101 13 [1,5,11,0,8,10,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358794 : Forces 13 101 14 [1,5,11,12,8,10,9,0,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step408898 : Forces 13 101 15 [1,5,11,12,8,10,9,13,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step408899 : Forces 13 101 15 [1,5,11,12,8,10,9,13,2,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step358795 : Forces 13 101 14 [1,5,11,12,8,10,9,13,2,0,4,3] [] Required := by
  refine splitGap ?_ step408898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358796 : Forces 13 101 14 [1,5,11,12,8,10,9,0,2,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step270079 : Forces 13 101 13 [1,5,11,12,8,10,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step358794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358795⟩, True.intro⟩, step358796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358797 : Forces 13 101 14 [1,5,11,0,8,10,9,12,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358798 : Forces 13 101 14 [1,5,11,13,8,10,9,12,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step358799 : Forces 13 101 14 [1,5,11,0,8,10,9,12,2,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step270080 : Forces 13 101 13 [1,5,11,0,8,10,9,12,2,0,4,3] [] Required := by
  refine splitGap ?_ step358797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270081 : Forces 13 101 13 [1,5,11,0,8,10,9,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182346 : Forces 13 101 12 [1,5,11,0,8,10,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270080⟩, True.intro⟩, step270081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182347 : Forces 13 101 12 [1,5,0,11,8,10,9,0,2,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step270082 : Forces 13 101 13 [1,5,0,0,8,10,9,11,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step270083 : Forces 13 101 13 [1,5,12,0,8,10,9,11,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step270084 : Forces 13 101 13 [1,5,0,12,8,10,9,11,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step270085 : Forces 13 101 13 [1,5,0,0,8,10,9,11,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182348 : Forces 13 101 12 [1,5,0,0,8,10,9,11,2,0,4,3] [] Required := by
  refine splitGap ?_ step270082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270083⟩, step270084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182349 : Forces 13 101 12 [1,5,0,0,8,10,9,0,2,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step114237 : Forces 13 101 11 [1,5,0,0,8,10,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182346⟩, step182347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182348⟩, True.intro⟩, step182349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182350 : Forces 13 101 12 [1,5,0,0,8,0,9,10,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step358800 : Forces 13 101 14 [1,5,11,0,8,0,9,10,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step358801 : Forces 13 101 14 [1,5,11,13,8,0,9,10,2,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step358802 : Forces 13 101 14 [1,5,11,0,8,13,9,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step358803 : Forces 13 101 14 [1,5,11,0,8,0,9,10,2,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step270086 : Forces 13 101 13 [1,5,11,0,8,0,9,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step358800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358801⟩, True.intro⟩, step358802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182351 : Forces 13 101 12 [1,5,11,0,8,0,9,10,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step270086
  decide +kernel

theorem step182352 : Forces 13 101 12 [1,5,0,11,8,0,9,10,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step182353 : Forces 13 101 12 [1,5,0,0,8,11,9,10,2,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step182354 : Forces 13 101 12 [1,5,0,0,8,0,9,10,2,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step114238 : Forces 13 101 11 [1,5,0,0,8,0,9,10,2,0,4,3] [] Required := by
  refine splitGap ?_ step182350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182351⟩, step182352⟩, True.intro⟩, step182353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114239 : Forces 13 101 11 [1,5,0,0,8,0,9,0,2,10,4,3] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628b2c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step61482 : Forces 13 101 10 [1,5,0,0,8,0,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114235⟩, step114236⟩, True.intro⟩, step114237⟩, True.intro⟩, step114238⟩, True.intro⟩, step114239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114240 : Forces 13 101 11 [1,5,0,0,8,0,0,9,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step114241 : Forces 13 101 11 [1,5,10,0,8,0,0,9,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c731468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step114242 : Forces 13 101 11 [1,5,0,10,8,0,0,9,2,0,4,3] [] Required := by
  refine priced 4999 [(345,p 0x19314918a4154c9314398834518828c2),(172,p 0x19314918a4134c731431882c518828c2)] ?_
  decide +kernel

theorem step270087 : Forces 13 101 13 [1,5,0,0,8,10,0,9,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step270088 : Forces 13 101 13 [1,5,12,0,8,10,0,9,2,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step358804 : Forces 13 101 14 [1,5,0,12,8,10,0,9,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358805 : Forces 13 101 14 [1,5,13,12,8,10,0,9,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step408900 : Forces 13 101 15 [1,5,0,12,8,10,13,9,2,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408901 : Forces 13 101 15 [1,5,14,12,8,10,13,9,2,0,4,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step408902 : Forces 13 101 15 [1,5,0,12,8,10,13,9,2,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step358806 : Forces 13 101 14 [1,5,0,12,8,10,13,9,2,0,4,3] [] Required := by
  refine splitGap ?_ step408900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358807 : Forces 13 101 14 [1,5,0,12,8,10,0,9,2,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step270089 : Forces 13 101 13 [1,5,0,12,8,10,0,9,2,0,4,3] [] Required := by
  refine splitGap ?_ step358804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358806⟩, True.intro⟩, True.intro⟩, step358807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358808 : Forces 13 101 14 [1,5,0,0,8,10,12,9,2,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step358809 : Forces 13 101 14 [1,5,13,0,8,10,12,9,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step358810 : Forces 13 101 14 [1,5,0,13,8,10,12,9,2,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step358811 : Forces 13 101 14 [1,5,0,0,8,10,12,9,2,13,4,3] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step270090 : Forces 13 101 13 [1,5,0,0,8,10,12,9,2,0,4,3] [] Required := by
  refine splitGap ?_ step358808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358809⟩, step358810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270091 : Forces 13 101 13 [1,5,0,0,8,10,0,9,2,12,4,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step182355 : Forces 13 101 12 [1,5,0,0,8,10,0,9,2,0,4,3] [] Required := by
  refine splitGap ?_ step270087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270088⟩, step270089⟩, True.intro⟩, True.intro⟩, step270090⟩, True.intro⟩, True.intro⟩, step270091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114243 : Forces 13 101 11 [1,5,0,0,8,10,0,9,2,0,4,3] [] Required := by
  refine advance 7 9 ?_ step182355
  decide +kernel

theorem step114244 : Forces 13 101 11 [1,5,0,0,8,0,10,9,2,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628d2c518828c2),(2,p 0x18c61218c6)] ?_
  decide +kernel

theorem step114245 : Forces 13 101 11 [1,5,0,0,8,0,0,9,2,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step61483 : Forces 13 101 10 [1,5,0,0,8,0,0,9,2,0,4,3] [] Required := by
  refine splitGap ?_ step114240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114241⟩, step114242⟩, True.intro⟩, step114243⟩, step114244⟩, True.intro⟩, True.intro⟩, step114245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61484 : Forces 13 101 10 [1,5,0,0,8,0,0,0,2,9,4,3] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step28856 : Forces 13 101 9 [1,5,0,0,8,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61479⟩, step61480⟩, True.intro⟩, step61481⟩, step61482⟩, step61483⟩, True.intro⟩, step61484⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
