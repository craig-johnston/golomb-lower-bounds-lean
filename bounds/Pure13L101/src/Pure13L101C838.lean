import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step68543 : Forces 13 101 10 [1,3,0,0,5,0,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step125196 : Forces 13 101 11 [1,3,9,0,5,0,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step125197 : Forces 13 101 11 [1,3,9,10,5,0,0,0,7,0,6,2] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step125198 : Forces 13 101 11 [1,3,9,0,5,10,0,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step199220 : Forces 13 101 12 [1,3,9,0,5,0,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step199221 : Forces 13 101 12 [1,3,9,11,5,0,10,0,7,0,6,2] [] Required := by
  refine priced 5 [(1,p 0xc94a49325071e398a),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step414012 : Forces 13 101 15 [1,3,9,0,5,11,10,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step414013 : Forces 13 101 15 [1,3,9,14,5,11,10,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step414014 : Forces 13 101 15 [1,3,9,0,5,11,10,14,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step414015 : Forces 13 101 15 [1,3,9,0,5,11,10,0,7,14,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step368767 : Forces 13 101 14 [1,3,9,0,5,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step414012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414014⟩, True.intro⟩, step414015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289006 : Forces 13 101 13 [1,3,9,0,5,11,10,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step368767
  decide +kernel

theorem step199222 : Forces 13 101 12 [1,3,9,0,5,11,10,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step289006
  decide +kernel

theorem step414016 : Forces 13 101 15 [1,3,9,0,5,0,10,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step414017 : Forces 13 101 15 [1,3,9,14,5,0,10,11,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step436378 : Forces 13 101 16 [1,3,9,0,5,14,10,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436379 : Forces 13 101 16 [1,3,9,15,5,14,10,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step436380 : Forces 13 101 16 [1,3,9,0,5,14,10,11,7,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step414018 : Forces 13 101 15 [1,3,9,0,5,14,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step436378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414019 : Forces 13 101 15 [1,3,9,0,5,0,10,11,7,14,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step368768 : Forces 13 101 14 [1,3,9,0,5,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step414016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414017⟩, True.intro⟩, step414018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289007 : Forces 13 101 13 [1,3,9,0,5,0,10,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step368768
  decide +kernel

theorem step199223 : Forces 13 101 12 [1,3,9,0,5,0,10,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step289007
  decide +kernel

theorem step414020 : Forces 13 101 15 [1,3,9,0,5,0,10,0,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step414021 : Forces 13 101 15 [1,3,9,14,5,0,10,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step414022 : Forces 13 101 15 [1,3,9,0,5,14,10,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step414023 : Forces 13 101 15 [1,3,9,0,5,0,10,14,7,11,6,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step368769 : Forces 13 101 14 [1,3,9,0,5,0,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step414020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414021⟩, True.intro⟩, step414022⟩, True.intro⟩, step414023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289008 : Forces 13 101 13 [1,3,9,0,5,0,10,0,7,11,6,2] [] Required := by
  refine advance 0 3 ?_ step368769
  decide +kernel

theorem step199224 : Forces 13 101 12 [1,3,9,0,5,0,10,0,7,11,6,2] [] Required := by
  refine advance 1 3 ?_ step289008
  decide +kernel

theorem step125199 : Forces 13 101 11 [1,3,9,0,5,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step199220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199221⟩, True.intro⟩, step199222⟩, True.intro⟩, step199223⟩, True.intro⟩, step199224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199225 : Forces 13 101 12 [1,3,9,0,5,0,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step199226 : Forces 13 101 12 [1,3,9,11,5,0,0,10,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step199227 : Forces 13 101 12 [1,3,9,0,5,11,0,10,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step414024 : Forces 13 101 15 [1,3,9,0,5,0,11,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step414025 : Forces 13 101 15 [1,3,9,14,5,0,11,10,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step436381 : Forces 13 101 16 [1,3,9,0,5,14,11,10,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436382 : Forces 13 101 16 [1,3,9,15,5,14,11,10,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step436383 : Forces 13 101 16 [1,3,9,0,5,14,11,10,7,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step414026 : Forces 13 101 15 [1,3,9,0,5,14,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step436381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414027 : Forces 13 101 15 [1,3,9,0,5,0,11,10,7,14,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step368770 : Forces 13 101 14 [1,3,9,0,5,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step414024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414025⟩, True.intro⟩, step414026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289009 : Forces 13 101 13 [1,3,9,0,5,0,11,10,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step368770
  decide +kernel

theorem step199228 : Forces 13 101 12 [1,3,9,0,5,0,11,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step289009
  decide +kernel

theorem step199229 : Forces 13 101 12 [1,3,9,0,5,0,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125200 : Forces 13 101 11 [1,3,9,0,5,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step199225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199226⟩, True.intro⟩, step199227⟩, step199228⟩, True.intro⟩, True.intro⟩, step199229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125201 : Forces 13 101 11 [1,3,9,0,5,0,0,0,7,10,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf3463142908),(3334,p 0x113c63182108)] ?_
  decide +kernel

theorem step68544 : Forces 13 101 10 [1,3,9,0,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step125196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125197⟩, True.intro⟩, step125198⟩, step125199⟩, step125200⟩, True.intro⟩, step125201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125202 : Forces 13 101 11 [1,3,0,9,5,0,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step125203 : Forces 13 101 11 [1,3,10,9,5,0,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step199230 : Forces 13 101 12 [1,3,0,9,5,10,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step199231 : Forces 13 101 12 [1,3,11,9,5,10,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step289010 : Forces 13 101 13 [1,3,0,9,5,10,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289011 : Forces 13 101 13 [1,3,12,9,5,10,11,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step368771 : Forces 13 101 14 [1,3,0,9,5,10,11,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368772 : Forces 13 101 14 [1,3,13,9,5,10,11,12,7,0,6,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step368773 : Forces 13 101 14 [1,3,0,9,5,10,11,12,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step289012 : Forces 13 101 13 [1,3,0,9,5,10,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step368771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368774 : Forces 13 101 14 [1,3,0,9,5,10,11,0,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step368775 : Forces 13 101 14 [1,3,13,9,5,10,11,0,7,12,6,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step368776 : Forces 13 101 14 [1,3,0,9,5,10,11,13,7,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step289013 : Forces 13 101 13 [1,3,0,9,5,10,11,0,7,12,6,2] [] Required := by
  refine splitGap ?_ step368774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199232 : Forces 13 101 12 [1,3,0,9,5,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step289010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289012⟩, True.intro⟩, step289013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289014 : Forces 13 101 13 [1,3,0,9,5,10,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289015 : Forces 13 101 13 [1,3,12,9,5,10,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step368777 : Forces 13 101 14 [1,3,0,9,5,10,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368778 : Forces 13 101 14 [1,3,13,9,5,10,12,11,7,0,6,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step445908 : Forces 13 101 17 [1,3,0,9,5,10,12,11,7,13,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445909 : Forces 13 101 17 [1,3,16,9,5,10,12,11,7,13,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step436384 : Forces 13 101 16 [1,3,0,9,5,10,12,11,7,13,6,2] [] Required := by
  refine splitGap ?_ step445908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414028 : Forces 13 101 15 [1,3,0,9,5,10,12,11,7,13,6,2] [] Required := by
  refine advance 4 6 ?_ step436384
  decide +kernel

theorem step368779 : Forces 13 101 14 [1,3,0,9,5,10,12,11,7,13,6,2] [] Required := by
  refine advance 3 5 ?_ step414028
  decide +kernel

theorem step289016 : Forces 13 101 13 [1,3,0,9,5,10,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step368777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289017 : Forces 13 101 13 [1,3,0,9,5,10,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199233 : Forces 13 101 12 [1,3,0,9,5,10,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step289014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289016⟩, True.intro⟩, True.intro⟩, step289017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199234 : Forces 13 101 12 [1,3,0,9,5,10,0,0,7,11,6,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step125204 : Forces 13 101 11 [1,3,0,9,5,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step199230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199232⟩, step199233⟩, True.intro⟩, step199234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199235 : Forces 13 101 12 [1,3,0,9,5,0,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step199236 : Forces 13 101 12 [1,3,11,9,5,0,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step289018 : Forces 13 101 13 [1,3,0,9,5,11,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289019 : Forces 13 101 13 [1,3,12,9,5,11,10,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step368780 : Forces 13 101 14 [1,3,0,9,5,11,10,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368781 : Forces 13 101 14 [1,3,13,9,5,11,10,12,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step368782 : Forces 13 101 14 [1,3,0,9,5,11,10,12,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step289020 : Forces 13 101 13 [1,3,0,9,5,11,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step368780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289021 : Forces 13 101 13 [1,3,0,9,5,11,10,0,7,12,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step199237 : Forces 13 101 12 [1,3,0,9,5,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step289018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289020⟩, True.intro⟩, step289021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289022 : Forces 13 101 13 [1,3,0,9,5,0,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step289023 : Forces 13 101 13 [1,3,12,9,5,0,10,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step368783 : Forces 13 101 14 [1,3,0,9,5,12,10,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368784 : Forces 13 101 14 [1,3,13,9,5,12,10,11,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step368785 : Forces 13 101 14 [1,3,0,9,5,12,10,11,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step289024 : Forces 13 101 13 [1,3,0,9,5,12,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step368783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289025 : Forces 13 101 13 [1,3,0,9,5,0,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199238 : Forces 13 101 12 [1,3,0,9,5,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step289022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289023⟩, True.intro⟩, True.intro⟩, step289024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289026 : Forces 13 101 13 [1,3,0,9,5,0,10,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step289027 : Forces 13 101 13 [1,3,12,9,5,0,10,0,7,11,6,2] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step289028 : Forces 13 101 13 [1,3,0,9,5,12,10,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step289029 : Forces 13 101 13 [1,3,0,9,5,0,10,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199239 : Forces 13 101 12 [1,3,0,9,5,0,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step289026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289027⟩, True.intro⟩, True.intro⟩, step289028⟩, True.intro⟩, step289029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125205 : Forces 13 101 11 [1,3,0,9,5,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step199235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199236⟩, True.intro⟩, True.intro⟩, step199237⟩, True.intro⟩, step199238⟩, True.intro⟩, step199239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199240 : Forces 13 101 12 [1,3,0,9,5,0,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step199241 : Forces 13 101 12 [1,3,11,9,5,0,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step289030 : Forces 13 101 13 [1,3,0,9,5,11,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289031 : Forces 13 101 13 [1,3,12,9,5,11,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step368786 : Forces 13 101 14 [1,3,0,9,5,11,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368787 : Forces 13 101 14 [1,3,13,9,5,11,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step368788 : Forces 13 101 14 [1,3,0,9,5,11,12,10,7,13,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step289032 : Forces 13 101 13 [1,3,0,9,5,11,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step368786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289033 : Forces 13 101 13 [1,3,0,9,5,11,0,10,7,12,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step199242 : Forces 13 101 12 [1,3,0,9,5,11,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step289030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289032⟩, True.intro⟩, True.intro⟩, step289033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289034 : Forces 13 101 13 [1,3,0,9,5,0,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step289035 : Forces 13 101 13 [1,3,12,9,5,0,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step289036 : Forces 13 101 13 [1,3,0,9,5,12,11,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step368789 : Forces 13 101 14 [1,3,0,9,5,0,11,10,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step368790 : Forces 13 101 14 [1,3,13,9,5,0,11,10,7,12,6,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step368791 : Forces 13 101 14 [1,3,0,9,5,13,11,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step289037 : Forces 13 101 13 [1,3,0,9,5,0,11,10,7,12,6,2] [] Required := by
  refine splitGap ?_ step368789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368790⟩, True.intro⟩, True.intro⟩, step368791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199243 : Forces 13 101 12 [1,3,0,9,5,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step289034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289035⟩, True.intro⟩, True.intro⟩, step289036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199244 : Forces 13 101 12 [1,3,0,9,5,0,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125206 : Forces 13 101 11 [1,3,0,9,5,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step199240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199241⟩, True.intro⟩, True.intro⟩, step199242⟩, step199243⟩, True.intro⟩, True.intro⟩, step199244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199245 : Forces 13 101 12 [1,3,0,9,5,0,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step199246 : Forces 13 101 12 [1,3,11,9,5,0,0,0,7,10,6,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step199247 : Forces 13 101 12 [1,3,0,9,5,11,0,0,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step289038 : Forces 13 101 13 [1,3,0,9,5,0,11,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step289039 : Forces 13 101 13 [1,3,12,9,5,0,11,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step289040 : Forces 13 101 13 [1,3,0,9,5,12,11,0,7,10,6,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step289041 : Forces 13 101 13 [1,3,0,9,5,0,11,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step199248 : Forces 13 101 12 [1,3,0,9,5,0,11,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step289038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289039⟩, True.intro⟩, True.intro⟩, step289040⟩, True.intro⟩, step289041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199249 : Forces 13 101 12 [1,3,0,9,5,0,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step125207 : Forces 13 101 11 [1,3,0,9,5,0,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step199245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199246⟩, True.intro⟩, True.intro⟩, step199247⟩, step199248⟩, step199249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68545 : Forces 13 101 10 [1,3,0,9,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step125202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125203⟩, True.intro⟩, True.intro⟩, step125204⟩, step125205⟩, step125206⟩, True.intro⟩, step125207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125208 : Forces 13 101 11 [1,3,0,0,5,9,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step125209 : Forces 13 101 11 [1,3,10,0,5,9,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step199250 : Forces 13 101 12 [1,3,0,10,5,9,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step199251 : Forces 13 101 12 [1,3,11,10,5,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step289042 : Forces 13 101 13 [1,3,0,10,5,9,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289043 : Forces 13 101 13 [1,3,12,10,5,9,11,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step368792 : Forces 13 101 14 [1,3,0,10,5,9,11,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368793 : Forces 13 101 14 [1,3,13,10,5,9,11,12,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step368794 : Forces 13 101 14 [1,3,0,10,5,9,11,12,7,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step289044 : Forces 13 101 13 [1,3,0,10,5,9,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step368792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289045 : Forces 13 101 13 [1,3,0,10,5,9,11,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step199252 : Forces 13 101 12 [1,3,0,10,5,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step289042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289044⟩, True.intro⟩, step289045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289046 : Forces 13 101 13 [1,3,0,10,5,9,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289047 : Forces 13 101 13 [1,3,12,10,5,9,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step368795 : Forces 13 101 14 [1,3,0,10,5,9,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368796 : Forces 13 101 14 [1,3,13,10,5,9,12,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step368797 : Forces 13 101 14 [1,3,0,10,5,9,12,11,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step289048 : Forces 13 101 13 [1,3,0,10,5,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step368795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289049 : Forces 13 101 13 [1,3,0,10,5,9,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199253 : Forces 13 101 12 [1,3,0,10,5,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step289046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289048⟩, True.intro⟩, True.intro⟩, step289049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199254 : Forces 13 101 12 [1,3,0,10,5,9,0,0,7,11,6,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step125210 : Forces 13 101 11 [1,3,0,10,5,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step199250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199252⟩, step199253⟩, True.intro⟩, step199254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199255 : Forces 13 101 12 [1,3,0,0,5,9,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step199256 : Forces 13 101 12 [1,3,11,0,5,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step289050 : Forces 13 101 13 [1,3,0,11,5,9,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289051 : Forces 13 101 13 [1,3,12,11,5,9,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step289052 : Forces 13 101 13 [1,3,0,11,5,9,10,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step289053 : Forces 13 101 13 [1,3,0,11,5,9,10,0,7,12,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step199257 : Forces 13 101 12 [1,3,0,11,5,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step289050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289052⟩, True.intro⟩, step289053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289054 : Forces 13 101 13 [1,3,0,0,5,9,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368798 : Forces 13 101 14 [1,3,12,0,5,9,10,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step368799 : Forces 13 101 14 [1,3,12,13,5,9,10,11,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step368800 : Forces 13 101 14 [1,3,12,0,5,9,10,11,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step289055 : Forces 13 101 13 [1,3,12,0,5,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step368798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368801 : Forces 13 101 14 [1,3,0,12,5,9,10,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368802 : Forces 13 101 14 [1,3,13,12,5,9,10,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step368803 : Forces 13 101 14 [1,3,0,12,5,9,10,11,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step289056 : Forces 13 101 13 [1,3,0,12,5,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step368801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289057 : Forces 13 101 13 [1,3,0,0,5,9,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199258 : Forces 13 101 12 [1,3,0,0,5,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step289054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289055⟩, step289056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199259 : Forces 13 101 12 [1,3,0,0,5,9,10,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step125211 : Forces 13 101 11 [1,3,0,0,5,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step199255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199256⟩, step199257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199258⟩, True.intro⟩, step199259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199260 : Forces 13 101 12 [1,3,0,0,5,9,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step199261 : Forces 13 101 12 [1,3,11,0,5,9,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step289058 : Forces 13 101 13 [1,3,0,11,5,9,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289059 : Forces 13 101 13 [1,3,12,11,5,9,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step368804 : Forces 13 101 14 [1,3,0,11,5,9,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368805 : Forces 13 101 14 [1,3,13,11,5,9,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step368806 : Forces 13 101 14 [1,3,0,11,5,9,12,10,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step289060 : Forces 13 101 13 [1,3,0,11,5,9,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step368804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289061 : Forces 13 101 13 [1,3,0,11,5,9,0,10,7,12,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step199262 : Forces 13 101 12 [1,3,0,11,5,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step289058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289060⟩, True.intro⟩, True.intro⟩, step289061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289062 : Forces 13 101 13 [1,3,0,0,5,9,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368807 : Forces 13 101 14 [1,3,12,0,5,9,11,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step368808 : Forces 13 101 14 [1,3,12,13,5,9,11,10,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step368809 : Forces 13 101 14 [1,3,12,0,5,9,11,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step289063 : Forces 13 101 13 [1,3,12,0,5,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step368807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289064 : Forces 13 101 13 [1,3,0,12,5,9,11,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step289065 : Forces 13 101 13 [1,3,0,0,5,9,11,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step199263 : Forces 13 101 12 [1,3,0,0,5,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step289062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289063⟩, step289064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199264 : Forces 13 101 12 [1,3,0,0,5,9,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125212 : Forces 13 101 11 [1,3,0,0,5,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step199260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199261⟩, step199262⟩, True.intro⟩, True.intro⟩, step199263⟩, True.intro⟩, True.intro⟩, step199264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199265 : Forces 13 101 12 [1,3,0,0,5,9,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step199266 : Forces 13 101 12 [1,3,11,0,5,9,0,0,7,10,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step199267 : Forces 13 101 12 [1,3,0,11,5,9,0,0,7,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step199268 : Forces 13 101 12 [1,3,0,0,5,9,11,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step199269 : Forces 13 101 12 [1,3,0,0,5,9,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step125213 : Forces 13 101 11 [1,3,0,0,5,9,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step199265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199266⟩, step199267⟩, True.intro⟩, True.intro⟩, step199268⟩, step199269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68546 : Forces 13 101 10 [1,3,0,0,5,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step125208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125209⟩, step125210⟩, True.intro⟩, True.intro⟩, step125211⟩, step125212⟩, True.intro⟩, step125213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125214 : Forces 13 101 11 [1,3,0,0,5,0,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step199270 : Forces 13 101 12 [1,3,10,0,5,0,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step199271 : Forces 13 101 12 [1,3,10,11,5,0,9,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step289066 : Forces 13 101 13 [1,3,10,0,5,11,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step289067 : Forces 13 101 13 [1,3,10,12,5,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step436385 : Forces 13 101 16 [1,3,10,0,5,11,9,12,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436386 : Forces 13 101 16 [1,3,10,15,5,11,9,12,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step436387 : Forces 13 101 16 [1,3,10,0,5,11,9,12,7,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step414029 : Forces 13 101 15 [1,3,10,0,5,11,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step436385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368810 : Forces 13 101 14 [1,3,10,0,5,11,9,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step414029
  decide +kernel

theorem step289068 : Forces 13 101 13 [1,3,10,0,5,11,9,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step368810
  decide +kernel

theorem step289069 : Forces 13 101 13 [1,3,10,0,5,11,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step199272 : Forces 13 101 12 [1,3,10,0,5,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step289066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289068⟩, True.intro⟩, step289069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289070 : Forces 13 101 13 [1,3,10,0,5,0,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step289071 : Forces 13 101 13 [1,3,10,12,5,0,9,11,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step436388 : Forces 13 101 16 [1,3,10,0,5,12,9,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436389 : Forces 13 101 16 [1,3,10,15,5,12,9,11,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step436390 : Forces 13 101 16 [1,3,10,0,5,12,9,11,7,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step414030 : Forces 13 101 15 [1,3,10,0,5,12,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step436388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368811 : Forces 13 101 14 [1,3,10,0,5,12,9,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step414030
  decide +kernel

theorem step289072 : Forces 13 101 13 [1,3,10,0,5,12,9,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step368811
  decide +kernel

theorem step289073 : Forces 13 101 13 [1,3,10,0,5,0,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step199273 : Forces 13 101 12 [1,3,10,0,5,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step289070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289071⟩, True.intro⟩, step289072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289074 : Forces 13 101 13 [1,3,10,0,5,0,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step289075 : Forces 13 101 13 [1,3,10,12,5,0,9,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step289076 : Forces 13 101 13 [1,3,10,0,5,12,9,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step289077 : Forces 13 101 13 [1,3,10,0,5,0,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199274 : Forces 13 101 12 [1,3,10,0,5,0,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step289074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289075⟩, True.intro⟩, step289076⟩, True.intro⟩, step289077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125215 : Forces 13 101 11 [1,3,10,0,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step199270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199271⟩, True.intro⟩, step199272⟩, True.intro⟩, step199273⟩, True.intro⟩, step199274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199275 : Forces 13 101 12 [1,3,0,10,5,0,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step199276 : Forces 13 101 12 [1,3,11,10,5,0,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step289078 : Forces 13 101 13 [1,3,0,10,5,11,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289079 : Forces 13 101 13 [1,3,12,10,5,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step368812 : Forces 13 101 14 [1,3,0,10,5,11,9,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368813 : Forces 13 101 14 [1,3,13,10,5,11,9,12,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step368814 : Forces 13 101 14 [1,3,0,10,5,11,9,12,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step289080 : Forces 13 101 13 [1,3,0,10,5,11,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step368812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289081 : Forces 13 101 13 [1,3,0,10,5,11,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step199277 : Forces 13 101 12 [1,3,0,10,5,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step289078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289080⟩, True.intro⟩, step289081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289082 : Forces 13 101 13 [1,3,0,10,5,0,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step289083 : Forces 13 101 13 [1,3,12,10,5,0,9,11,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step289084 : Forces 13 101 13 [1,3,0,10,5,12,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step289085 : Forces 13 101 13 [1,3,0,10,5,0,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step199278 : Forces 13 101 12 [1,3,0,10,5,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step289082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289083⟩, True.intro⟩, True.intro⟩, step289084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289086 : Forces 13 101 13 [1,3,0,10,5,0,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step289087 : Forces 13 101 13 [1,3,12,10,5,0,9,0,7,11,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step289088 : Forces 13 101 13 [1,3,0,10,5,12,9,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step289089 : Forces 13 101 13 [1,3,0,10,5,0,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199279 : Forces 13 101 12 [1,3,0,10,5,0,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step289086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289087⟩, True.intro⟩, True.intro⟩, step289088⟩, True.intro⟩, step289089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125216 : Forces 13 101 11 [1,3,0,10,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step199275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199276⟩, True.intro⟩, True.intro⟩, step199277⟩, True.intro⟩, step199278⟩, True.intro⟩, step199279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199280 : Forces 13 101 12 [1,3,0,0,5,10,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step199281 : Forces 13 101 12 [1,3,11,0,5,10,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step289090 : Forces 13 101 13 [1,3,0,11,5,10,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step289091 : Forces 13 101 13 [1,3,12,11,5,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step289092 : Forces 13 101 13 [1,3,0,11,5,10,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step289093 : Forces 13 101 13 [1,3,0,11,5,10,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step199282 : Forces 13 101 12 [1,3,0,11,5,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step289090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289092⟩, True.intro⟩, step289093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289094 : Forces 13 101 13 [1,3,0,0,5,10,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step289095 : Forces 13 101 13 [1,3,12,0,5,10,9,11,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step289096 : Forces 13 101 13 [1,3,0,12,5,10,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step289097 : Forces 13 101 13 [1,3,0,0,5,10,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step199283 : Forces 13 101 12 [1,3,0,0,5,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step289094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289095⟩, step289096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199284 : Forces 13 101 12 [1,3,0,0,5,10,9,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step125217 : Forces 13 101 11 [1,3,0,0,5,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step199280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199281⟩, step199282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199283⟩, True.intro⟩, step199284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199285 : Forces 13 101 12 [1,3,0,0,5,0,9,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step289098 : Forces 13 101 13 [1,3,11,0,5,0,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step289099 : Forces 13 101 13 [1,3,11,12,5,0,9,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step289100 : Forces 13 101 13 [1,3,11,0,5,12,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step289101 : Forces 13 101 13 [1,3,11,0,5,0,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step199286 : Forces 13 101 12 [1,3,11,0,5,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step289098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289099⟩, True.intro⟩, step289100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289102 : Forces 13 101 13 [1,3,0,11,5,0,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step289103 : Forces 13 101 13 [1,3,12,11,5,0,9,10,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step289104 : Forces 13 101 13 [1,3,0,11,5,12,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step289105 : Forces 13 101 13 [1,3,0,11,5,0,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step199287 : Forces 13 101 12 [1,3,0,11,5,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step289102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289103⟩, True.intro⟩, True.intro⟩, step289104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289106 : Forces 13 101 13 [1,3,0,0,5,11,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step289107 : Forces 13 101 13 [1,3,12,0,5,11,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step289108 : Forces 13 101 13 [1,3,0,12,5,11,9,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step289109 : Forces 13 101 13 [1,3,0,0,5,11,9,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step199288 : Forces 13 101 12 [1,3,0,0,5,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step289106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289107⟩, step289108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199289 : Forces 13 101 12 [1,3,0,0,5,0,9,10,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step125218 : Forces 13 101 11 [1,3,0,0,5,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step199285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199286⟩, step199287⟩, True.intro⟩, step199288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199290 : Forces 13 101 12 [1,3,0,0,5,0,9,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step289110 : Forces 13 101 13 [1,3,11,0,5,0,9,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step289111 : Forces 13 101 13 [1,3,11,12,5,0,9,0,7,10,6,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step289112 : Forces 13 101 13 [1,3,11,0,5,12,9,0,7,10,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step289113 : Forces 13 101 13 [1,3,11,0,5,0,9,12,7,10,6,2] [] Required := by
  refine priced 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] ?_
  decide +kernel

theorem step199291 : Forces 13 101 12 [1,3,11,0,5,0,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step289110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289111⟩, True.intro⟩, step289112⟩, True.intro⟩, step289113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199292 : Forces 13 101 12 [1,3,0,11,5,0,9,0,7,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step199293 : Forces 13 101 12 [1,3,0,0,5,11,9,0,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step199294 : Forces 13 101 12 [1,3,0,0,5,0,9,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step125219 : Forces 13 101 11 [1,3,0,0,5,0,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step199290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199291⟩, step199292⟩, True.intro⟩, step199293⟩, True.intro⟩, step199294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68547 : Forces 13 101 10 [1,3,0,0,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step125214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125215⟩, step125216⟩, True.intro⟩, step125217⟩, True.intro⟩, step125218⟩, True.intro⟩, step125219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125220 : Forces 13 101 11 [1,3,0,0,5,0,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step199295 : Forces 13 101 12 [1,3,10,0,5,0,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step199296 : Forces 13 101 12 [1,3,10,11,5,0,0,9,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step199297 : Forces 13 101 12 [1,3,10,0,5,11,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step289114 : Forces 13 101 13 [1,3,10,0,5,0,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step289115 : Forces 13 101 13 [1,3,10,12,5,0,11,9,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step436391 : Forces 13 101 16 [1,3,10,0,5,12,11,9,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436392 : Forces 13 101 16 [1,3,10,15,5,12,11,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step436393 : Forces 13 101 16 [1,3,10,0,5,12,11,9,7,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step414031 : Forces 13 101 15 [1,3,10,0,5,12,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step436391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368815 : Forces 13 101 14 [1,3,10,0,5,12,11,9,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step414031
  decide +kernel

theorem step289116 : Forces 13 101 13 [1,3,10,0,5,12,11,9,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step368815
  decide +kernel

theorem step289117 : Forces 13 101 13 [1,3,10,0,5,0,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step199298 : Forces 13 101 12 [1,3,10,0,5,0,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step289114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289115⟩, True.intro⟩, step289116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199299 : Forces 13 101 12 [1,3,10,0,5,0,0,9,7,11,6,2] [] Required := by
  refine priced 9998 [(833,p 0x1344731468a41852082902),(2500,p 0x113463142108)] ?_
  decide +kernel

theorem step125221 : Forces 13 101 11 [1,3,10,0,5,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step199295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199296⟩, True.intro⟩, step199297⟩, step199298⟩, True.intro⟩, True.intro⟩, step199299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199300 : Forces 13 101 12 [1,3,0,10,5,0,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step199301 : Forces 13 101 12 [1,3,11,10,5,0,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step199302 : Forces 13 101 12 [1,3,0,10,5,11,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step289118 : Forces 13 101 13 [1,3,0,10,5,0,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step289119 : Forces 13 101 13 [1,3,12,10,5,0,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step289120 : Forces 13 101 13 [1,3,0,10,5,12,11,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step289121 : Forces 13 101 13 [1,3,0,10,5,0,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step199303 : Forces 13 101 12 [1,3,0,10,5,0,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step289118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289119⟩, True.intro⟩, True.intro⟩, step289120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289122 : Forces 13 101 13 [1,3,0,10,5,0,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step289123 : Forces 13 101 13 [1,3,12,10,5,0,0,9,7,11,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step289124 : Forces 13 101 13 [1,3,0,10,5,12,0,9,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step368816 : Forces 13 101 14 [1,3,0,10,5,0,12,9,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step368817 : Forces 13 101 14 [1,3,13,10,5,0,12,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368818 : Forces 13 101 14 [1,3,0,10,5,13,12,9,7,11,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step289125 : Forces 13 101 13 [1,3,0,10,5,0,12,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step368816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368817⟩, True.intro⟩, True.intro⟩, step368818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199304 : Forces 13 101 12 [1,3,0,10,5,0,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step289122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289123⟩, True.intro⟩, True.intro⟩, step289124⟩, step289125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125222 : Forces 13 101 11 [1,3,0,10,5,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step199300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199301⟩, True.intro⟩, True.intro⟩, step199302⟩, step199303⟩, True.intro⟩, True.intro⟩, step199304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199305 : Forces 13 101 12 [1,3,0,0,5,10,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step199306 : Forces 13 101 12 [1,3,11,0,5,10,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step199307 : Forces 13 101 12 [1,3,0,11,5,10,0,9,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step289126 : Forces 13 101 13 [1,3,0,0,5,10,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step289127 : Forces 13 101 13 [1,3,12,0,5,10,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step289128 : Forces 13 101 13 [1,3,0,12,5,10,11,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step289129 : Forces 13 101 13 [1,3,0,0,5,10,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step199308 : Forces 13 101 12 [1,3,0,0,5,10,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step289126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289127⟩, step289128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289130 : Forces 13 101 13 [1,3,0,0,5,10,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step289131 : Forces 13 101 13 [1,3,12,0,5,10,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step289132 : Forces 13 101 13 [1,3,0,12,5,10,0,9,7,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step289133 : Forces 13 101 13 [1,3,0,0,5,10,12,9,7,11,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step199309 : Forces 13 101 12 [1,3,0,0,5,10,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step289130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289131⟩, step289132⟩, True.intro⟩, True.intro⟩, step289133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125223 : Forces 13 101 11 [1,3,0,0,5,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step199305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199306⟩, step199307⟩, True.intro⟩, True.intro⟩, step199308⟩, True.intro⟩, True.intro⟩, step199309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199310 : Forces 13 101 12 [1,3,0,0,5,0,10,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step289134 : Forces 13 101 13 [1,3,11,0,5,0,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step289135 : Forces 13 101 13 [1,3,11,12,5,0,10,9,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step368819 : Forces 13 101 14 [1,3,11,0,5,12,10,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step368820 : Forces 13 101 14 [1,3,11,13,5,12,10,9,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step368821 : Forces 13 101 14 [1,3,11,0,5,12,10,9,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step289136 : Forces 13 101 13 [1,3,11,0,5,12,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step368819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289137 : Forces 13 101 13 [1,3,11,0,5,0,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step199311 : Forces 13 101 12 [1,3,11,0,5,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step289134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289135⟩, True.intro⟩, step289136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199312 : Forces 13 101 12 [1,3,0,11,5,0,10,9,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step199313 : Forces 13 101 12 [1,3,0,0,5,11,10,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step199314 : Forces 13 101 12 [1,3,0,0,5,0,10,9,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step125224 : Forces 13 101 11 [1,3,0,0,5,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step199310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199311⟩, step199312⟩, True.intro⟩, step199313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125225 : Forces 13 101 11 [1,3,0,0,5,0,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step68548 : Forces 13 101 10 [1,3,0,0,5,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step125220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125221⟩, step125222⟩, True.intro⟩, step125223⟩, step125224⟩, True.intro⟩, True.intro⟩, step125225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125226 : Forces 13 101 11 [1,3,0,0,5,0,0,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step125227 : Forces 13 101 11 [1,3,10,0,5,0,0,0,7,9,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf3463142908),(3334,p 0x113c63182108)] ?_
  decide +kernel

theorem step125228 : Forces 13 101 11 [1,3,0,10,5,0,0,0,7,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step125229 : Forces 13 101 11 [1,3,0,0,5,10,0,0,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step199315 : Forces 13 101 12 [1,3,0,0,5,0,10,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step199316 : Forces 13 101 12 [1,3,11,0,5,0,10,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step199317 : Forces 13 101 12 [1,3,0,11,5,0,10,0,7,9,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step199318 : Forces 13 101 12 [1,3,0,0,5,11,10,0,7,9,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step289138 : Forces 13 101 13 [1,3,0,0,5,0,10,11,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step289139 : Forces 13 101 13 [1,3,12,0,5,0,10,11,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289140 : Forces 13 101 13 [1,3,0,12,5,0,10,11,7,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step289141 : Forces 13 101 13 [1,3,0,0,5,12,10,11,7,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step199319 : Forces 13 101 12 [1,3,0,0,5,0,10,11,7,9,6,2] [] Required := by
  refine splitGap ?_ step289138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289139⟩, step289140⟩, True.intro⟩, step289141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125230 : Forces 13 101 11 [1,3,0,0,5,0,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step199315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199316⟩, step199317⟩, True.intro⟩, step199318⟩, True.intro⟩, step199319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125231 : Forces 13 101 11 [1,3,0,0,5,0,0,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step68549 : Forces 13 101 10 [1,3,0,0,5,0,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step125226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125227⟩, step125228⟩, True.intro⟩, step125229⟩, step125230⟩, step125231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32181 : Forces 13 101 9 [1,3,0,0,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step68543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68544⟩, step68545⟩, True.intro⟩, step68546⟩, step68547⟩, step68548⟩, True.intro⟩, step68549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14441 : Forces 13 101 8 [1,3,0,0,5,0,0,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32181
  decide +kernel

end Pure13L101
