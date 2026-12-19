import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step132208 : Forces 13 101 11 [1,3,9,0,8,0,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step132209 : Forces 13 101 11 [1,3,9,10,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step208503 : Forces 13 101 12 [1,3,9,0,8,10,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step208504 : Forces 13 101 12 [1,3,9,11,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a4954c839839ca),(1428,p 0x2239ce)] ?_
  decide +kernel

theorem step417210 : Forces 13 101 15 [1,3,9,0,8,10,11,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437826 : Forces 13 101 16 [1,3,9,14,8,10,11,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437827 : Forces 13 101 16 [1,3,9,14,8,10,11,15,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step437828 : Forces 13 101 16 [1,3,9,14,8,10,11,0,6,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step417211 : Forces 13 101 15 [1,3,9,14,8,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437827⟩, True.intro⟩, step437828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437829 : Forces 13 101 16 [1,3,9,0,8,10,11,14,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437830 : Forces 13 101 16 [1,3,9,15,8,10,11,14,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 35 ?_
  decide +kernel

theorem step437831 : Forces 13 101 16 [1,3,9,0,8,10,11,14,6,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step417212 : Forces 13 101 15 [1,3,9,0,8,10,11,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step437829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417213 : Forces 13 101 15 [1,3,9,0,8,10,11,0,6,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step375742 : Forces 13 101 14 [1,3,9,0,8,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417212⟩, True.intro⟩, step417213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300846 : Forces 13 101 13 [1,3,9,0,8,10,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375742
  decide +kernel

theorem step208505 : Forces 13 101 12 [1,3,9,0,8,10,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300846
  decide +kernel

theorem step417214 : Forces 13 101 15 [1,3,9,0,8,10,0,11,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step437832 : Forces 13 101 16 [1,3,9,14,8,10,0,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437833 : Forces 13 101 16 [1,3,9,14,8,10,15,11,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step437834 : Forces 13 101 16 [1,3,9,14,8,10,0,11,6,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step417215 : Forces 13 101 15 [1,3,9,14,8,10,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437833⟩, True.intro⟩, True.intro⟩, step437834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437835 : Forces 13 101 16 [1,3,9,0,8,10,14,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437836 : Forces 13 101 16 [1,3,9,15,8,10,14,11,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 35 ?_
  decide +kernel

theorem step437837 : Forces 13 101 16 [1,3,9,0,8,10,14,11,6,15,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step417216 : Forces 13 101 15 [1,3,9,0,8,10,14,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437838 : Forces 13 101 16 [1,3,9,0,8,10,0,11,6,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step437839 : Forces 13 101 16 [1,3,9,15,8,10,0,11,6,14,5,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step437840 : Forces 13 101 16 [1,3,9,0,8,10,15,11,6,14,5,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step417217 : Forces 13 101 15 [1,3,9,0,8,10,0,11,6,14,5,2] [] Required := by
  refine splitGap ?_ step437838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437839⟩, True.intro⟩, True.intro⟩, step437840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375743 : Forces 13 101 14 [1,3,9,0,8,10,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step417214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417215⟩, True.intro⟩, True.intro⟩, step417216⟩, True.intro⟩, True.intro⟩, step417217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300847 : Forces 13 101 13 [1,3,9,0,8,10,0,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375743
  decide +kernel

theorem step208506 : Forces 13 101 12 [1,3,9,0,8,10,0,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300847
  decide +kernel

theorem step208507 : Forces 13 101 12 [1,3,9,0,8,10,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132210 : Forces 13 101 11 [1,3,9,0,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208504⟩, True.intro⟩, True.intro⟩, step208505⟩, step208506⟩, True.intro⟩, step208507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208508 : Forces 13 101 12 [1,3,9,0,8,0,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step208509 : Forces 13 101 12 [1,3,9,11,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step417218 : Forces 13 101 15 [1,3,9,0,8,11,10,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437841 : Forces 13 101 16 [1,3,9,14,8,11,10,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437842 : Forces 13 101 16 [1,3,9,14,8,11,10,15,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step437843 : Forces 13 101 16 [1,3,9,14,8,11,10,0,6,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step417219 : Forces 13 101 15 [1,3,9,14,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437842⟩, True.intro⟩, step437843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437844 : Forces 13 101 16 [1,3,9,0,8,11,10,14,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437845 : Forces 13 101 16 [1,3,9,15,8,11,10,14,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step437846 : Forces 13 101 16 [1,3,9,0,8,11,10,14,6,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step417220 : Forces 13 101 15 [1,3,9,0,8,11,10,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step437844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417221 : Forces 13 101 15 [1,3,9,0,8,11,10,0,6,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step375744 : Forces 13 101 14 [1,3,9,0,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417220⟩, True.intro⟩, step417221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300848 : Forces 13 101 13 [1,3,9,0,8,11,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375744
  decide +kernel

theorem step208510 : Forces 13 101 12 [1,3,9,0,8,11,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300848
  decide +kernel

theorem step417222 : Forces 13 101 15 [1,3,9,0,8,0,10,11,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417223 : Forces 13 101 15 [1,3,9,14,8,0,10,11,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step437847 : Forces 13 101 16 [1,3,9,0,8,14,10,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437848 : Forces 13 101 16 [1,3,9,15,8,14,10,11,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step437849 : Forces 13 101 16 [1,3,9,0,8,14,10,11,6,15,5,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step417224 : Forces 13 101 15 [1,3,9,0,8,14,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417225 : Forces 13 101 15 [1,3,9,0,8,0,10,11,6,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step375745 : Forces 13 101 14 [1,3,9,0,8,0,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step417222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417223⟩, True.intro⟩, step417224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300849 : Forces 13 101 13 [1,3,9,0,8,0,10,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375745
  decide +kernel

theorem step208511 : Forces 13 101 12 [1,3,9,0,8,0,10,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300849
  decide +kernel

theorem step208512 : Forces 13 101 12 [1,3,9,0,8,0,10,0,6,11,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step132211 : Forces 13 101 11 [1,3,9,0,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208509⟩, True.intro⟩, step208510⟩, True.intro⟩, step208511⟩, True.intro⟩, step208512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132212 : Forces 13 101 11 [1,3,9,0,8,0,0,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step132213 : Forces 13 101 11 [1,3,9,0,8,0,0,0,6,10,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf3463142908),(3334,p 0x113c63182108)] ?_
  decide +kernel

theorem step72678 : Forces 13 101 10 [1,3,9,0,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132209⟩, True.intro⟩, step132210⟩, step132211⟩, step132212⟩, True.intro⟩, step132213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132214 : Forces 13 101 11 [1,3,0,9,8,0,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step132215 : Forces 13 101 11 [1,3,10,9,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step208513 : Forces 13 101 12 [1,3,0,9,8,10,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step208514 : Forces 13 101 12 [1,3,11,9,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step300850 : Forces 13 101 13 [1,3,0,9,8,10,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step300851 : Forces 13 101 13 [1,3,12,9,8,10,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step300852 : Forces 13 101 13 [1,3,0,9,8,10,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step300853 : Forces 13 101 13 [1,3,0,9,8,10,11,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step208515 : Forces 13 101 12 [1,3,0,9,8,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300852⟩, True.intro⟩, step300853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208516 : Forces 13 101 12 [1,3,0,9,8,10,0,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step208517 : Forces 13 101 12 [1,3,0,9,8,10,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132216 : Forces 13 101 11 [1,3,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208515⟩, step208516⟩, True.intro⟩, step208517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208518 : Forces 13 101 12 [1,3,0,9,8,0,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step208519 : Forces 13 101 12 [1,3,11,9,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step300854 : Forces 13 101 13 [1,3,0,9,8,11,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step300855 : Forces 13 101 13 [1,3,12,9,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step300856 : Forces 13 101 13 [1,3,0,9,8,11,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300857 : Forces 13 101 13 [1,3,0,9,8,11,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208520 : Forces 13 101 12 [1,3,0,9,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300856⟩, True.intro⟩, step300857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208521 : Forces 13 101 12 [1,3,0,9,8,0,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step208522 : Forces 13 101 12 [1,3,0,9,8,0,10,0,6,11,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step132217 : Forces 13 101 11 [1,3,0,9,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208519⟩, True.intro⟩, True.intro⟩, step208520⟩, True.intro⟩, step208521⟩, True.intro⟩, step208522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208523 : Forces 13 101 12 [1,3,0,9,8,0,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step300858 : Forces 13 101 13 [1,3,11,9,8,0,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step300859 : Forces 13 101 13 [1,3,11,9,8,12,0,10,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step300860 : Forces 13 101 13 [1,3,11,9,8,0,12,10,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step300861 : Forces 13 101 13 [1,3,11,9,8,0,0,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step208524 : Forces 13 101 12 [1,3,11,9,8,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300859⟩, step300860⟩, True.intro⟩, True.intro⟩, step300861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300862 : Forces 13 101 13 [1,3,0,9,8,11,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300863 : Forces 13 101 13 [1,3,12,9,8,11,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300864 : Forces 13 101 13 [1,3,0,9,8,11,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300865 : Forces 13 101 13 [1,3,0,9,8,11,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208525 : Forces 13 101 12 [1,3,0,9,8,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300864⟩, True.intro⟩, True.intro⟩, step300865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300866 : Forces 13 101 13 [1,3,0,9,8,0,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300867 : Forces 13 101 13 [1,3,12,9,8,0,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375746 : Forces 13 101 14 [1,3,0,9,8,12,11,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375747 : Forces 13 101 14 [1,3,13,9,8,12,11,10,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375748 : Forces 13 101 14 [1,3,0,9,8,12,11,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300868 : Forces 13 101 13 [1,3,0,9,8,12,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300869 : Forces 13 101 13 [1,3,0,9,8,0,11,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step208526 : Forces 13 101 12 [1,3,0,9,8,0,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300867⟩, True.intro⟩, True.intro⟩, step300868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208527 : Forces 13 101 12 [1,3,0,9,8,0,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132218 : Forces 13 101 11 [1,3,0,9,8,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208524⟩, True.intro⟩, True.intro⟩, step208525⟩, step208526⟩, True.intro⟩, True.intro⟩, step208527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132219 : Forces 13 101 11 [1,3,0,9,8,0,0,0,6,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72679 : Forces 13 101 10 [1,3,0,9,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132215⟩, True.intro⟩, True.intro⟩, step132216⟩, step132217⟩, step132218⟩, True.intro⟩, step132219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132220 : Forces 13 101 11 [1,3,0,0,8,9,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step208528 : Forces 13 101 12 [1,3,10,0,8,9,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step300870 : Forces 13 101 13 [1,3,10,11,8,9,0,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step300871 : Forces 13 101 13 [1,3,10,11,8,9,12,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step437850 : Forces 13 101 16 [1,3,10,11,8,9,0,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437851 : Forces 13 101 16 [1,3,10,11,8,9,15,12,6,0,5,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step437852 : Forces 13 101 16 [1,3,10,11,8,9,0,12,6,15,5,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step417226 : Forces 13 101 15 [1,3,10,11,8,9,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step437850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437851⟩, True.intro⟩, True.intro⟩, step437852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375749 : Forces 13 101 14 [1,3,10,11,8,9,0,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417226
  decide +kernel

theorem step300872 : Forces 13 101 13 [1,3,10,11,8,9,0,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375749
  decide +kernel

theorem step300873 : Forces 13 101 13 [1,3,10,11,8,9,0,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208529 : Forces 13 101 12 [1,3,10,11,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300871⟩, step300872⟩, True.intro⟩, step300873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300874 : Forces 13 101 13 [1,3,10,0,8,9,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step300875 : Forces 13 101 13 [1,3,10,12,8,9,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step437853 : Forces 13 101 16 [1,3,10,0,8,9,11,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437854 : Forces 13 101 16 [1,3,10,15,8,9,11,12,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step437855 : Forces 13 101 16 [1,3,10,0,8,9,11,12,6,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step417227 : Forces 13 101 15 [1,3,10,0,8,9,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step437853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375750 : Forces 13 101 14 [1,3,10,0,8,9,11,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417227
  decide +kernel

theorem step300876 : Forces 13 101 13 [1,3,10,0,8,9,11,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375750
  decide +kernel

theorem step300877 : Forces 13 101 13 [1,3,10,0,8,9,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208530 : Forces 13 101 12 [1,3,10,0,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300876⟩, True.intro⟩, step300877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208531 : Forces 13 101 12 [1,3,10,0,8,9,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208532 : Forces 13 101 12 [1,3,10,0,8,9,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step132221 : Forces 13 101 11 [1,3,10,0,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208529⟩, True.intro⟩, True.intro⟩, step208530⟩, step208531⟩, True.intro⟩, step208532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208533 : Forces 13 101 12 [1,3,0,10,8,9,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step300878 : Forces 13 101 13 [1,3,11,10,8,9,0,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step300879 : Forces 13 101 13 [1,3,11,10,8,9,12,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step300880 : Forces 13 101 13 [1,3,11,10,8,9,0,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step300881 : Forces 13 101 13 [1,3,11,10,8,9,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208534 : Forces 13 101 12 [1,3,11,10,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300879⟩, step300880⟩, True.intro⟩, step300881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300882 : Forces 13 101 13 [1,3,0,10,8,9,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step375751 : Forces 13 101 14 [1,3,12,10,8,9,11,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375752 : Forces 13 101 14 [1,3,12,10,8,9,11,13,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step375753 : Forces 13 101 14 [1,3,12,10,8,9,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300883 : Forces 13 101 13 [1,3,12,10,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step375751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375752⟩, True.intro⟩, step375753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300884 : Forces 13 101 13 [1,3,0,10,8,9,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step300885 : Forces 13 101 13 [1,3,0,10,8,9,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208535 : Forces 13 101 12 [1,3,0,10,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300884⟩, True.intro⟩, step300885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208536 : Forces 13 101 12 [1,3,0,10,8,9,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208537 : Forces 13 101 12 [1,3,0,10,8,9,0,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132222 : Forces 13 101 11 [1,3,0,10,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208535⟩, step208536⟩, True.intro⟩, step208537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208538 : Forces 13 101 12 [1,3,0,0,8,9,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step300886 : Forces 13 101 13 [1,3,11,0,8,9,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step300887 : Forces 13 101 13 [1,3,11,12,8,9,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step375754 : Forces 13 101 14 [1,3,11,0,8,9,10,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375755 : Forces 13 101 14 [1,3,11,13,8,9,10,12,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step375756 : Forces 13 101 14 [1,3,11,0,8,9,10,12,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step300888 : Forces 13 101 13 [1,3,11,0,8,9,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step375754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300889 : Forces 13 101 13 [1,3,11,0,8,9,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208539 : Forces 13 101 12 [1,3,11,0,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300888⟩, True.intro⟩, step300889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208540 : Forces 13 101 12 [1,3,0,11,8,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step208541 : Forces 13 101 12 [1,3,0,0,8,9,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208542 : Forces 13 101 12 [1,3,0,0,8,9,10,0,6,11,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step132223 : Forces 13 101 11 [1,3,0,0,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208539⟩, step208540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208541⟩, True.intro⟩, step208542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208543 : Forces 13 101 12 [1,3,0,0,8,9,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step300890 : Forces 13 101 13 [1,3,11,0,8,9,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step375757 : Forces 13 101 14 [1,3,11,12,8,9,0,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375758 : Forces 13 101 14 [1,3,11,12,8,9,13,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step375759 : Forces 13 101 14 [1,3,11,12,8,9,0,10,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300891 : Forces 13 101 13 [1,3,11,12,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375758⟩, True.intro⟩, True.intro⟩, step375759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375760 : Forces 13 101 14 [1,3,11,0,8,9,12,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375761 : Forces 13 101 14 [1,3,11,13,8,9,12,10,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step375762 : Forces 13 101 14 [1,3,11,0,8,9,12,10,6,13,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step300892 : Forces 13 101 13 [1,3,11,0,8,9,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300893 : Forces 13 101 13 [1,3,11,0,8,9,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208544 : Forces 13 101 12 [1,3,11,0,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300891⟩, True.intro⟩, True.intro⟩, step300892⟩, True.intro⟩, True.intro⟩, step300893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300894 : Forces 13 101 13 [1,3,0,11,8,9,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300895 : Forces 13 101 13 [1,3,12,11,8,9,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300896 : Forces 13 101 13 [1,3,0,11,8,9,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300897 : Forces 13 101 13 [1,3,0,11,8,9,0,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208545 : Forces 13 101 12 [1,3,0,11,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300896⟩, True.intro⟩, True.intro⟩, step300897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300898 : Forces 13 101 13 [1,3,0,0,8,9,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300899 : Forces 13 101 13 [1,3,12,0,8,9,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300900 : Forces 13 101 13 [1,3,0,12,8,9,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step300901 : Forces 13 101 13 [1,3,0,0,8,9,11,10,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208546 : Forces 13 101 12 [1,3,0,0,8,9,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300899⟩, step300900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208547 : Forces 13 101 12 [1,3,0,0,8,9,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132224 : Forces 13 101 11 [1,3,0,0,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208544⟩, step208545⟩, True.intro⟩, True.intro⟩, step208546⟩, True.intro⟩, True.intro⟩, step208547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132225 : Forces 13 101 11 [1,3,0,0,8,9,0,0,6,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72680 : Forces 13 101 10 [1,3,0,0,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132221⟩, step132222⟩, True.intro⟩, True.intro⟩, step132223⟩, step132224⟩, True.intro⟩, step132225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132226 : Forces 13 101 11 [1,3,0,0,8,0,9,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step208548 : Forces 13 101 12 [1,3,10,0,8,0,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step300902 : Forces 13 101 13 [1,3,10,11,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step300903 : Forces 13 101 13 [1,3,10,11,8,12,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step300904 : Forces 13 101 13 [1,3,10,11,8,0,9,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step300905 : Forces 13 101 13 [1,3,10,11,8,0,9,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208549 : Forces 13 101 12 [1,3,10,11,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300903⟩, True.intro⟩, step300904⟩, True.intro⟩, step300905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300906 : Forces 13 101 13 [1,3,10,0,8,11,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step300907 : Forces 13 101 13 [1,3,10,12,8,11,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step437856 : Forces 13 101 16 [1,3,10,0,8,11,9,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437857 : Forces 13 101 16 [1,3,10,15,8,11,9,12,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step437858 : Forces 13 101 16 [1,3,10,0,8,11,9,12,6,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step417228 : Forces 13 101 15 [1,3,10,0,8,11,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step437856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375763 : Forces 13 101 14 [1,3,10,0,8,11,9,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417228
  decide +kernel

theorem step300908 : Forces 13 101 13 [1,3,10,0,8,11,9,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375763
  decide +kernel

theorem step300909 : Forces 13 101 13 [1,3,10,0,8,11,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208550 : Forces 13 101 12 [1,3,10,0,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300908⟩, True.intro⟩, step300909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300910 : Forces 13 101 13 [1,3,10,0,8,0,9,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step300911 : Forces 13 101 13 [1,3,10,12,8,0,9,11,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step300912 : Forces 13 101 13 [1,3,10,0,8,12,9,11,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step300913 : Forces 13 101 13 [1,3,10,0,8,0,9,11,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step208551 : Forces 13 101 12 [1,3,10,0,8,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300911⟩, True.intro⟩, step300912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208552 : Forces 13 101 12 [1,3,10,0,8,0,9,0,6,11,5,2] [] Required := by
  refine priced 10002 [(312,p 0x2a4a0e3c731458a41842082102),(313,p 0x26420e3c731458a41842082102),(313,p 0x26420e3c631458a41842082102),(2187,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step132227 : Forces 13 101 11 [1,3,10,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208549⟩, True.intro⟩, step208550⟩, True.intro⟩, step208551⟩, True.intro⟩, step208552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208553 : Forces 13 101 12 [1,3,0,10,8,0,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step300914 : Forces 13 101 13 [1,3,11,10,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step300915 : Forces 13 101 13 [1,3,11,10,8,12,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step300916 : Forces 13 101 13 [1,3,11,10,8,0,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step300917 : Forces 13 101 13 [1,3,11,10,8,0,9,0,6,12,5,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step208554 : Forces 13 101 12 [1,3,11,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300915⟩, True.intro⟩, step300916⟩, True.intro⟩, step300917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300918 : Forces 13 101 13 [1,3,0,10,8,11,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step375764 : Forces 13 101 14 [1,3,12,10,8,11,9,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375765 : Forces 13 101 14 [1,3,12,10,8,11,9,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step375766 : Forces 13 101 14 [1,3,12,10,8,11,9,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300919 : Forces 13 101 13 [1,3,12,10,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step375764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375765⟩, True.intro⟩, step375766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300920 : Forces 13 101 13 [1,3,0,10,8,11,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step300921 : Forces 13 101 13 [1,3,0,10,8,11,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208555 : Forces 13 101 12 [1,3,0,10,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300920⟩, True.intro⟩, step300921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300922 : Forces 13 101 13 [1,3,0,10,8,0,9,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300923 : Forces 13 101 13 [1,3,12,10,8,0,9,11,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step300924 : Forces 13 101 13 [1,3,0,10,8,12,9,11,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step300925 : Forces 13 101 13 [1,3,0,10,8,0,9,11,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step208556 : Forces 13 101 12 [1,3,0,10,8,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300923⟩, True.intro⟩, True.intro⟩, step300924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208557 : Forces 13 101 12 [1,3,0,10,8,0,9,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132228 : Forces 13 101 11 [1,3,0,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208554⟩, True.intro⟩, True.intro⟩, step208555⟩, True.intro⟩, step208556⟩, True.intro⟩, step208557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208558 : Forces 13 101 12 [1,3,0,0,8,10,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step300926 : Forces 13 101 13 [1,3,11,0,8,10,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step300927 : Forces 13 101 13 [1,3,11,12,8,10,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step300928 : Forces 13 101 13 [1,3,11,0,8,10,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step300929 : Forces 13 101 13 [1,3,11,0,8,10,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208559 : Forces 13 101 12 [1,3,11,0,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step300926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300928⟩, True.intro⟩, step300929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208560 : Forces 13 101 12 [1,3,0,11,8,10,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step300930 : Forces 13 101 13 [1,3,0,0,8,10,9,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step375767 : Forces 13 101 14 [1,3,12,0,8,10,9,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375768 : Forces 13 101 14 [1,3,12,13,8,10,9,11,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step375769 : Forces 13 101 14 [1,3,12,0,8,10,9,11,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step300931 : Forces 13 101 13 [1,3,12,0,8,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step375767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300932 : Forces 13 101 13 [1,3,0,12,8,10,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step300933 : Forces 13 101 13 [1,3,0,0,8,10,9,11,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208561 : Forces 13 101 12 [1,3,0,0,8,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step300930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300931⟩, step300932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208562 : Forces 13 101 12 [1,3,0,0,8,10,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132229 : Forces 13 101 11 [1,3,0,0,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208559⟩, step208560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208561⟩, True.intro⟩, step208562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208563 : Forces 13 101 12 [1,3,0,0,8,0,9,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step300934 : Forces 13 101 13 [1,3,11,0,8,0,9,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step375770 : Forces 13 101 14 [1,3,11,12,8,0,9,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449765 : Forces 13 101 18 [1,3,11,12,8,13,9,10,6,0,5,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449766 : Forces 13 101 18 [1,3,11,12,8,13,9,10,6,17,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step446301 : Forces 13 101 17 [1,3,11,12,8,13,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step449765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437859 : Forces 13 101 16 [1,3,11,12,8,13,9,10,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step446301
  decide +kernel

theorem step417229 : Forces 13 101 15 [1,3,11,12,8,13,9,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step437859
  decide +kernel

theorem step375771 : Forces 13 101 14 [1,3,11,12,8,13,9,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step417229
  decide +kernel

theorem step375772 : Forces 13 101 14 [1,3,11,12,8,0,9,10,6,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300935 : Forces 13 101 13 [1,3,11,12,8,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375773 : Forces 13 101 14 [1,3,11,0,8,12,9,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375774 : Forces 13 101 14 [1,3,11,13,8,12,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step375775 : Forces 13 101 14 [1,3,11,0,8,12,9,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300936 : Forces 13 101 13 [1,3,11,0,8,12,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300937 : Forces 13 101 13 [1,3,11,0,8,0,9,10,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step208564 : Forces 13 101 12 [1,3,11,0,8,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step300934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300935⟩, True.intro⟩, step300936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208565 : Forces 13 101 12 [1,3,0,11,8,0,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step208566 : Forces 13 101 12 [1,3,0,0,8,11,9,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step208567 : Forces 13 101 12 [1,3,0,0,8,0,9,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132230 : Forces 13 101 11 [1,3,0,0,8,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208564⟩, step208565⟩, True.intro⟩, step208566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208568 : Forces 13 101 12 [1,3,0,0,8,0,9,0,6,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step208569 : Forces 13 101 12 [1,3,11,0,8,0,9,0,6,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step300938 : Forces 13 101 13 [1,3,0,11,8,0,9,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step300939 : Forces 13 101 13 [1,3,12,11,8,0,9,0,6,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step300940 : Forces 13 101 13 [1,3,0,11,8,12,9,0,6,10,5,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step300941 : Forces 13 101 13 [1,3,0,11,8,0,9,12,6,10,5,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step208570 : Forces 13 101 12 [1,3,0,11,8,0,9,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step300938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300939⟩, True.intro⟩, True.intro⟩, step300940⟩, True.intro⟩, step300941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208571 : Forces 13 101 12 [1,3,0,0,8,11,9,0,6,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step208572 : Forces 13 101 12 [1,3,0,0,8,0,9,11,6,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132231 : Forces 13 101 11 [1,3,0,0,8,0,9,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step208568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208569⟩, step208570⟩, True.intro⟩, step208571⟩, True.intro⟩, step208572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72681 : Forces 13 101 10 [1,3,0,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132227⟩, step132228⟩, True.intro⟩, step132229⟩, True.intro⟩, step132230⟩, True.intro⟩, step132231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132232 : Forces 13 101 11 [1,3,0,0,8,0,0,9,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step208573 : Forces 13 101 12 [1,3,10,0,8,0,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step208574 : Forces 13 101 12 [1,3,10,11,8,0,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step300942 : Forces 13 101 13 [1,3,10,0,8,11,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446302 : Forces 13 101 17 [1,3,10,12,8,11,0,9,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446303 : Forces 13 101 17 [1,3,10,12,8,11,16,9,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446304 : Forces 13 101 17 [1,3,10,12,8,11,0,9,6,16,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step437860 : Forces 13 101 16 [1,3,10,12,8,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step446302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446303⟩, True.intro⟩, True.intro⟩, step446304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417230 : Forces 13 101 15 [1,3,10,12,8,11,0,9,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437860
  decide +kernel

theorem step375776 : Forces 13 101 14 [1,3,10,12,8,11,0,9,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417230
  decide +kernel

theorem step300943 : Forces 13 101 13 [1,3,10,12,8,11,0,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375776
  decide +kernel

theorem step446305 : Forces 13 101 17 [1,3,10,0,8,11,12,9,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446306 : Forces 13 101 17 [1,3,10,16,8,11,12,9,6,0,5,2] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step446307 : Forces 13 101 17 [1,3,10,0,8,11,12,9,6,16,5,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step437861 : Forces 13 101 16 [1,3,10,0,8,11,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step446305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417231 : Forces 13 101 15 [1,3,10,0,8,11,12,9,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437861
  decide +kernel

theorem step375777 : Forces 13 101 14 [1,3,10,0,8,11,12,9,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417231
  decide +kernel

theorem step300944 : Forces 13 101 13 [1,3,10,0,8,11,12,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375777
  decide +kernel

theorem step300945 : Forces 13 101 13 [1,3,10,0,8,11,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208575 : Forces 13 101 12 [1,3,10,0,8,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300943⟩, True.intro⟩, True.intro⟩, step300944⟩, True.intro⟩, True.intro⟩, step300945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300946 : Forces 13 101 13 [1,3,10,0,8,0,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step300947 : Forces 13 101 13 [1,3,10,12,8,0,11,9,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step300948 : Forces 13 101 13 [1,3,10,0,8,12,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step300949 : Forces 13 101 13 [1,3,10,0,8,0,11,9,6,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step208576 : Forces 13 101 12 [1,3,10,0,8,0,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300947⟩, True.intro⟩, step300948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208577 : Forces 13 101 12 [1,3,10,0,8,0,0,9,6,11,5,2] [] Required := by
  refine priced 5 [(1,p 0x113c631458841842082102),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step132233 : Forces 13 101 11 [1,3,10,0,8,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208574⟩, True.intro⟩, step208575⟩, step208576⟩, True.intro⟩, True.intro⟩, step208577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208578 : Forces 13 101 12 [1,3,0,10,8,0,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step208579 : Forces 13 101 12 [1,3,11,10,8,0,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300950 : Forces 13 101 13 [1,3,0,10,8,11,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300951 : Forces 13 101 13 [1,3,12,10,8,11,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375778 : Forces 13 101 14 [1,3,0,10,8,11,12,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375779 : Forces 13 101 14 [1,3,13,10,8,11,12,9,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step375780 : Forces 13 101 14 [1,3,0,10,8,11,12,9,6,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step300952 : Forces 13 101 13 [1,3,0,10,8,11,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step375778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300953 : Forces 13 101 13 [1,3,0,10,8,11,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208580 : Forces 13 101 12 [1,3,0,10,8,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300952⟩, True.intro⟩, True.intro⟩, step300953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300954 : Forces 13 101 13 [1,3,0,10,8,0,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300955 : Forces 13 101 13 [1,3,12,10,8,0,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300956 : Forces 13 101 13 [1,3,0,10,8,12,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step300957 : Forces 13 101 13 [1,3,0,10,8,0,11,9,6,12,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step208581 : Forces 13 101 12 [1,3,0,10,8,0,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300955⟩, True.intro⟩, True.intro⟩, step300956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208582 : Forces 13 101 12 [1,3,0,10,8,0,0,9,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132234 : Forces 13 101 11 [1,3,0,10,8,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208579⟩, True.intro⟩, True.intro⟩, step208580⟩, step208581⟩, True.intro⟩, True.intro⟩, step208582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208583 : Forces 13 101 12 [1,3,0,0,8,10,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step208584 : Forces 13 101 12 [1,3,11,0,8,10,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300958 : Forces 13 101 13 [1,3,0,11,8,10,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300959 : Forces 13 101 13 [1,3,12,11,8,10,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375781 : Forces 13 101 14 [1,3,0,11,8,10,12,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375782 : Forces 13 101 14 [1,3,13,11,8,10,12,9,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step375783 : Forces 13 101 14 [1,3,0,11,8,10,12,9,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step300960 : Forces 13 101 13 [1,3,0,11,8,10,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step375781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300961 : Forces 13 101 13 [1,3,0,11,8,10,0,9,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208585 : Forces 13 101 12 [1,3,0,11,8,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300960⟩, True.intro⟩, True.intro⟩, step300961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300962 : Forces 13 101 13 [1,3,0,0,8,10,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300963 : Forces 13 101 13 [1,3,12,0,8,10,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300964 : Forces 13 101 13 [1,3,0,12,8,10,11,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step300965 : Forces 13 101 13 [1,3,0,0,8,10,11,9,6,12,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step208586 : Forces 13 101 12 [1,3,0,0,8,10,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step300962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300963⟩, step300964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208587 : Forces 13 101 12 [1,3,0,0,8,10,0,9,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132235 : Forces 13 101 11 [1,3,0,0,8,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208584⟩, step208585⟩, True.intro⟩, True.intro⟩, step208586⟩, True.intro⟩, True.intro⟩, step208587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208588 : Forces 13 101 12 [1,3,0,0,8,0,10,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step208589 : Forces 13 101 12 [1,3,11,0,8,0,10,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step208590 : Forces 13 101 12 [1,3,0,11,8,0,10,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step208591 : Forces 13 101 12 [1,3,0,0,8,11,10,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step208592 : Forces 13 101 12 [1,3,0,0,8,0,10,9,6,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step132236 : Forces 13 101 11 [1,3,0,0,8,0,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208589⟩, step208590⟩, True.intro⟩, step208591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132237 : Forces 13 101 11 [1,3,0,0,8,0,0,9,6,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72682 : Forces 13 101 10 [1,3,0,0,8,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step132232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132233⟩, step132234⟩, True.intro⟩, step132235⟩, step132236⟩, True.intro⟩, True.intro⟩, step132237⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
