import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step149403 : Forces 13 101 11 [1,6,9,0,4,8,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step149404 : Forces 13 101 11 [1,6,9,10,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step227830 : Forces 13 101 12 [1,6,9,0,4,8,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step227831 : Forces 13 101 12 [1,6,9,11,4,8,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step389000 : Forces 13 101 14 [1,6,9,0,4,8,10,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step389001 : Forces 13 101 14 [1,6,9,13,4,8,10,11,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step425378 : Forces 13 101 15 [1,6,9,0,4,8,10,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425379 : Forces 13 101 15 [1,6,9,14,4,8,10,11,13,0,3,2] [] Required := by
  refine collision 0 5 6 9 34 ?_
  decide +kernel

theorem step425380 : Forces 13 101 15 [1,6,9,0,4,8,10,11,13,14,3,2] [] Required := by
  refine priced 4 [(1,p 0x2908),(2,p 0x2108)] ?_
  decide +kernel

theorem step389002 : Forces 13 101 14 [1,6,9,0,4,8,10,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step425378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389003 : Forces 13 101 14 [1,6,9,0,4,8,10,11,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321192 : Forces 13 101 13 [1,6,9,0,4,8,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step389000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389002⟩, step389003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227832 : Forces 13 101 12 [1,6,9,0,4,8,10,11,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321192
  decide +kernel

theorem step389004 : Forces 13 101 14 [1,6,9,0,4,8,10,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389005 : Forces 13 101 14 [1,6,9,13,4,8,10,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step425381 : Forces 13 101 15 [1,6,9,0,4,8,10,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425382 : Forces 13 101 15 [1,6,9,14,4,8,10,13,11,0,3,2] [] Required := by
  refine collision 0 5 6 9 34 ?_
  decide +kernel

theorem step425383 : Forces 13 101 15 [1,6,9,0,4,8,10,13,11,14,3,2] [] Required := by
  refine priced 4 [(1,p 0x2908),(2,p 0x2108)] ?_
  decide +kernel

theorem step389006 : Forces 13 101 14 [1,6,9,0,4,8,10,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step425381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389007 : Forces 13 101 14 [1,6,9,0,4,8,10,0,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321193 : Forces 13 101 13 [1,6,9,0,4,8,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step389004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389006⟩, True.intro⟩, step389007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227833 : Forces 13 101 12 [1,6,9,0,4,8,10,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321193
  decide +kernel

theorem step227834 : Forces 13 101 12 [1,6,9,0,4,8,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149405 : Forces 13 101 11 [1,6,9,0,4,8,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227832⟩, step227833⟩, step227834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227835 : Forces 13 101 12 [1,6,9,0,4,8,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step227836 : Forces 13 101 12 [1,6,9,11,4,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step389008 : Forces 13 101 14 [1,6,9,0,4,8,11,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step389009 : Forces 13 101 14 [1,6,9,13,4,8,11,10,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step389010 : Forces 13 101 14 [1,6,9,0,4,8,11,10,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step389011 : Forces 13 101 14 [1,6,9,0,4,8,11,10,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321194 : Forces 13 101 13 [1,6,9,0,4,8,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step389008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389010⟩, step389011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227837 : Forces 13 101 12 [1,6,9,0,4,8,11,10,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321194
  decide +kernel

theorem step389012 : Forces 13 101 14 [1,6,9,0,4,8,0,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389013 : Forces 13 101 14 [1,6,9,13,4,8,0,10,11,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step389014 : Forces 13 101 14 [1,6,9,0,4,8,13,10,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step389015 : Forces 13 101 14 [1,6,9,0,4,8,0,10,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321195 : Forces 13 101 13 [1,6,9,0,4,8,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step389012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389013⟩, True.intro⟩, True.intro⟩, step389014⟩, True.intro⟩, True.intro⟩, step389015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227838 : Forces 13 101 12 [1,6,9,0,4,8,0,10,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321195
  decide +kernel

theorem step227839 : Forces 13 101 12 [1,6,9,0,4,8,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149406 : Forces 13 101 11 [1,6,9,0,4,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227836⟩, True.intro⟩, True.intro⟩, step227837⟩, True.intro⟩, step227838⟩, step227839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227840 : Forces 13 101 12 [1,6,9,0,4,8,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step227841 : Forces 13 101 12 [1,6,9,11,4,8,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step389016 : Forces 13 101 14 [1,6,9,0,4,8,11,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389017 : Forces 13 101 14 [1,6,9,13,4,8,11,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step389018 : Forces 13 101 14 [1,6,9,0,4,8,11,13,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step389019 : Forces 13 101 14 [1,6,9,0,4,8,11,0,10,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321196 : Forces 13 101 13 [1,6,9,0,4,8,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step389016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389018⟩, True.intro⟩, step389019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227842 : Forces 13 101 12 [1,6,9,0,4,8,11,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321196
  decide +kernel

theorem step389020 : Forces 13 101 14 [1,6,9,0,4,8,0,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389021 : Forces 13 101 14 [1,6,9,13,4,8,0,11,10,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step389022 : Forces 13 101 14 [1,6,9,0,4,8,13,11,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step389023 : Forces 13 101 14 [1,6,9,0,4,8,0,11,10,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321197 : Forces 13 101 13 [1,6,9,0,4,8,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step389020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389021⟩, True.intro⟩, True.intro⟩, step389022⟩, True.intro⟩, True.intro⟩, step389023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227843 : Forces 13 101 12 [1,6,9,0,4,8,0,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321197
  decide +kernel

theorem step227844 : Forces 13 101 12 [1,6,9,0,4,8,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149407 : Forces 13 101 11 [1,6,9,0,4,8,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227841⟩, True.intro⟩, True.intro⟩, step227842⟩, step227843⟩, True.intro⟩, step227844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149408 : Forces 13 101 11 [1,6,9,0,4,8,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step87495 : Forces 13 101 10 [1,6,9,0,4,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149404⟩, True.intro⟩, True.intro⟩, step149405⟩, step149406⟩, step149407⟩, step149408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149409 : Forces 13 101 11 [1,6,0,9,4,8,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step149410 : Forces 13 101 11 [1,6,10,9,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step227845 : Forces 13 101 12 [1,6,0,9,4,8,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step227846 : Forces 13 101 12 [1,6,11,9,4,8,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step227847 : Forces 13 101 12 [1,6,0,9,4,8,10,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step425384 : Forces 13 101 15 [1,6,0,9,4,8,10,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step425385 : Forces 13 101 15 [1,6,14,9,4,8,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step441906 : Forces 13 101 16 [1,6,0,9,4,8,10,14,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step441907 : Forces 13 101 16 [1,6,15,9,4,8,10,14,11,0,3,2] [] Required := by
  refine collision 0 5 6 9 35 ?_
  decide +kernel

theorem step441908 : Forces 13 101 16 [1,6,0,9,4,8,10,14,11,15,3,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step425386 : Forces 13 101 15 [1,6,0,9,4,8,10,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step441906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441909 : Forces 13 101 16 [1,6,0,9,4,8,10,0,11,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step441910 : Forces 13 101 16 [1,6,15,9,4,8,10,0,11,14,3,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step441911 : Forces 13 101 16 [1,6,0,9,4,8,10,15,11,14,3,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step425387 : Forces 13 101 15 [1,6,0,9,4,8,10,0,11,14,3,2] [] Required := by
  refine splitGap ?_ step441909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389024 : Forces 13 101 14 [1,6,0,9,4,8,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step425384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425386⟩, True.intro⟩, step425387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321198 : Forces 13 101 13 [1,6,0,9,4,8,10,0,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389024
  decide +kernel

theorem step227848 : Forces 13 101 12 [1,6,0,9,4,8,10,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321198
  decide +kernel

theorem step227849 : Forces 13 101 12 [1,6,0,9,4,8,10,0,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c842020c6),(1,p 0x264210)] ?_
  decide +kernel

theorem step149411 : Forces 13 101 11 [1,6,0,9,4,8,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227847⟩, step227848⟩, step227849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227850 : Forces 13 101 12 [1,6,0,9,4,8,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step227851 : Forces 13 101 12 [1,6,11,9,4,8,0,10,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step227852 : Forces 13 101 12 [1,6,0,9,4,8,11,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step227853 : Forces 13 101 12 [1,6,0,9,4,8,0,10,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step227854 : Forces 13 101 12 [1,6,0,9,4,8,0,10,0,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x94a439ce24318818c2),(3,p 0x94a439ce)] ?_
  decide +kernel

theorem step149412 : Forces 13 101 11 [1,6,0,9,4,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227852⟩, True.intro⟩, step227853⟩, step227854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227855 : Forces 13 101 12 [1,6,0,9,4,8,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step227856 : Forces 13 101 12 [1,6,11,9,4,8,0,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step425388 : Forces 13 101 15 [1,6,0,9,4,8,11,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step425389 : Forces 13 101 15 [1,6,14,9,4,8,11,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step441912 : Forces 13 101 16 [1,6,0,9,4,8,11,14,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step441913 : Forces 13 101 16 [1,6,15,9,4,8,11,14,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step441914 : Forces 13 101 16 [1,6,0,9,4,8,11,14,10,15,3,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step425390 : Forces 13 101 15 [1,6,0,9,4,8,11,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step441912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425391 : Forces 13 101 15 [1,6,0,9,4,8,11,0,10,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389025 : Forces 13 101 14 [1,6,0,9,4,8,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step425388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425390⟩, True.intro⟩, step425391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321199 : Forces 13 101 13 [1,6,0,9,4,8,11,0,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389025
  decide +kernel

theorem step227857 : Forces 13 101 12 [1,6,0,9,4,8,11,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321199
  decide +kernel

theorem step227858 : Forces 13 101 12 [1,6,0,9,4,8,0,11,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step227859 : Forces 13 101 12 [1,6,0,9,4,8,0,0,10,11,3,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step149413 : Forces 13 101 11 [1,6,0,9,4,8,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227857⟩, step227858⟩, True.intro⟩, step227859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149414 : Forces 13 101 11 [1,6,0,9,4,8,0,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step87496 : Forces 13 101 10 [1,6,0,9,4,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149411⟩, step149412⟩, step149413⟩, step149414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149415 : Forces 13 101 11 [1,6,0,0,4,8,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step149416 : Forces 13 101 11 [1,6,10,0,4,8,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step227860 : Forces 13 101 12 [1,6,0,10,4,8,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step227861 : Forces 13 101 12 [1,6,11,10,4,8,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step389026 : Forces 13 101 14 [1,6,0,10,4,8,9,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389027 : Forces 13 101 14 [1,6,13,10,4,8,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441915 : Forces 13 101 16 [1,6,0,10,4,8,9,11,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step441916 : Forces 13 101 16 [1,6,15,10,4,8,9,11,13,0,3,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step441917 : Forces 13 101 16 [1,6,0,10,4,8,9,11,13,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step425392 : Forces 13 101 15 [1,6,0,10,4,8,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step441915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389028 : Forces 13 101 14 [1,6,0,10,4,8,9,11,13,0,3,2] [] Required := by
  refine advance 3 5 ?_ step425392
  decide +kernel

theorem step389029 : Forces 13 101 14 [1,6,0,10,4,8,9,11,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step321200 : Forces 13 101 13 [1,6,0,10,4,8,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step389026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389028⟩, step389029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227862 : Forces 13 101 12 [1,6,0,10,4,8,9,11,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321200
  decide +kernel

theorem step389030 : Forces 13 101 14 [1,6,0,10,4,8,9,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389031 : Forces 13 101 14 [1,6,13,10,4,8,9,0,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step389032 : Forces 13 101 14 [1,6,0,10,4,8,9,13,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step389033 : Forces 13 101 14 [1,6,0,10,4,8,9,0,11,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x842018c6)] ?_
  decide +kernel

theorem step321201 : Forces 13 101 13 [1,6,0,10,4,8,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step389030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389032⟩, True.intro⟩, step389033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227863 : Forces 13 101 12 [1,6,0,10,4,8,9,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321201
  decide +kernel

theorem step227864 : Forces 13 101 12 [1,6,0,10,4,8,9,0,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149417 : Forces 13 101 11 [1,6,0,10,4,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227862⟩, step227863⟩, step227864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227865 : Forces 13 101 12 [1,6,0,0,4,8,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step227866 : Forces 13 101 12 [1,6,11,0,4,8,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step389034 : Forces 13 101 14 [1,6,0,11,4,8,9,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389035 : Forces 13 101 14 [1,6,13,11,4,8,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step389036 : Forces 13 101 14 [1,6,0,11,4,8,9,10,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step389037 : Forces 13 101 14 [1,6,0,11,4,8,9,10,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step321202 : Forces 13 101 13 [1,6,0,11,4,8,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step389034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389036⟩, step389037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227867 : Forces 13 101 12 [1,6,0,11,4,8,9,10,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321202
  decide +kernel

theorem step227868 : Forces 13 101 12 [1,6,0,0,4,8,9,10,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step389038 : Forces 13 101 14 [1,6,0,0,4,8,9,10,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step389039 : Forces 13 101 14 [1,6,13,0,4,8,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step389040 : Forces 13 101 14 [1,6,0,13,4,8,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step389041 : Forces 13 101 14 [1,6,0,0,4,8,9,10,13,11,3,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step321203 : Forces 13 101 13 [1,6,0,0,4,8,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step389038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389039⟩, step389040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227869 : Forces 13 101 12 [1,6,0,0,4,8,9,10,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step321203
  decide +kernel

theorem step149418 : Forces 13 101 11 [1,6,0,0,4,8,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227866⟩, step227867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227868⟩, step227869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227870 : Forces 13 101 12 [1,6,0,0,4,8,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step227871 : Forces 13 101 12 [1,6,11,0,4,8,9,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step389042 : Forces 13 101 14 [1,6,0,11,4,8,9,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389043 : Forces 13 101 14 [1,6,13,11,4,8,9,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step389044 : Forces 13 101 14 [1,6,0,11,4,8,9,13,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step389045 : Forces 13 101 14 [1,6,0,11,4,8,9,0,10,13,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step321204 : Forces 13 101 13 [1,6,0,11,4,8,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step389042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389044⟩, True.intro⟩, step389045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227872 : Forces 13 101 12 [1,6,0,11,4,8,9,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321204
  decide +kernel

theorem step227873 : Forces 13 101 12 [1,6,0,0,4,8,9,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step227874 : Forces 13 101 12 [1,6,0,0,4,8,9,0,10,11,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step149419 : Forces 13 101 11 [1,6,0,0,4,8,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227871⟩, step227872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227873⟩, True.intro⟩, step227874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149420 : Forces 13 101 11 [1,6,0,0,4,8,9,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step87497 : Forces 13 101 10 [1,6,0,0,4,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149416⟩, step149417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149418⟩, step149419⟩, step149420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149421 : Forces 13 101 11 [1,6,0,0,4,8,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step227875 : Forces 13 101 12 [1,6,10,0,4,8,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step227876 : Forces 13 101 12 [1,6,10,11,4,8,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step389046 : Forces 13 101 14 [1,6,10,0,4,8,11,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step389047 : Forces 13 101 14 [1,6,10,13,4,8,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step425393 : Forces 13 101 15 [1,6,10,0,4,8,11,9,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425394 : Forces 13 101 15 [1,6,10,14,4,8,11,9,13,0,3,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step425395 : Forces 13 101 15 [1,6,10,0,4,8,11,9,13,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389048 : Forces 13 101 14 [1,6,10,0,4,8,11,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step425393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389049 : Forces 13 101 14 [1,6,10,0,4,8,11,9,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step321205 : Forces 13 101 13 [1,6,10,0,4,8,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step389046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389048⟩, step389049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227877 : Forces 13 101 12 [1,6,10,0,4,8,11,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321205
  decide +kernel

theorem step389050 : Forces 13 101 14 [1,6,10,0,4,8,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389051 : Forces 13 101 14 [1,6,10,13,4,8,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step425396 : Forces 13 101 15 [1,6,10,0,4,8,13,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425397 : Forces 13 101 15 [1,6,10,14,4,8,13,9,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step425398 : Forces 13 101 15 [1,6,10,0,4,8,13,9,11,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step389052 : Forces 13 101 14 [1,6,10,0,4,8,13,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step425396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389053 : Forces 13 101 14 [1,6,10,0,4,8,0,9,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step321206 : Forces 13 101 13 [1,6,10,0,4,8,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step389050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389051⟩, True.intro⟩, True.intro⟩, step389052⟩, True.intro⟩, True.intro⟩, step389053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227878 : Forces 13 101 12 [1,6,10,0,4,8,0,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321206
  decide +kernel

theorem step227879 : Forces 13 101 12 [1,6,10,0,4,8,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149422 : Forces 13 101 11 [1,6,10,0,4,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step227875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227876⟩, True.intro⟩, True.intro⟩, step227877⟩, True.intro⟩, step227878⟩, step227879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227880 : Forces 13 101 12 [1,6,0,10,4,8,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step227881 : Forces 13 101 12 [1,6,11,10,4,8,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step389054 : Forces 13 101 14 [1,6,0,10,4,8,11,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389055 : Forces 13 101 14 [1,6,13,10,4,8,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389056 : Forces 13 101 14 [1,6,0,10,4,8,11,9,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step441918 : Forces 13 101 16 [1,6,0,10,4,8,11,9,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441919 : Forces 13 101 16 [1,6,15,10,4,8,11,9,0,13,3,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step441920 : Forces 13 101 16 [1,6,0,10,4,8,11,9,15,13,3,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step425399 : Forces 13 101 15 [1,6,0,10,4,8,11,9,0,13,3,2] [] Required := by
  refine splitGap ?_ step441918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389057 : Forces 13 101 14 [1,6,0,10,4,8,11,9,0,13,3,2] [] Required := by
  refine advance 3 5 ?_ step425399
  decide +kernel

theorem step321207 : Forces 13 101 13 [1,6,0,10,4,8,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step389054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389056⟩, step389057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227882 : Forces 13 101 12 [1,6,0,10,4,8,11,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321207
  decide +kernel

theorem step389058 : Forces 13 101 14 [1,6,0,10,4,8,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389059 : Forces 13 101 14 [1,6,13,10,4,8,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389060 : Forces 13 101 14 [1,6,0,10,4,8,13,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step441921 : Forces 13 101 16 [1,6,0,10,4,8,0,9,11,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step441922 : Forces 13 101 16 [1,6,15,10,4,8,0,9,11,13,3,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step441923 : Forces 13 101 16 [1,6,0,10,4,8,15,9,11,13,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step425400 : Forces 13 101 15 [1,6,0,10,4,8,0,9,11,13,3,2] [] Required := by
  refine splitGap ?_ step441921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389061 : Forces 13 101 14 [1,6,0,10,4,8,0,9,11,13,3,2] [] Required := by
  refine advance 3 5 ?_ step425400
  decide +kernel

theorem step321208 : Forces 13 101 13 [1,6,0,10,4,8,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step389058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389060⟩, True.intro⟩, True.intro⟩, step389061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227883 : Forces 13 101 12 [1,6,0,10,4,8,0,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321208
  decide +kernel

theorem step227884 : Forces 13 101 12 [1,6,0,10,4,8,0,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149423 : Forces 13 101 11 [1,6,0,10,4,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step227880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227882⟩, True.intro⟩, step227883⟩, step227884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227885 : Forces 13 101 12 [1,6,0,0,4,8,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step227886 : Forces 13 101 12 [1,6,11,0,4,8,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step389062 : Forces 13 101 14 [1,6,0,11,4,8,10,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389063 : Forces 13 101 14 [1,6,13,11,4,8,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step389064 : Forces 13 101 14 [1,6,0,11,4,8,10,9,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step389065 : Forces 13 101 14 [1,6,0,11,4,8,10,9,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321209 : Forces 13 101 13 [1,6,0,11,4,8,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step389062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389064⟩, step389065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227887 : Forces 13 101 12 [1,6,0,11,4,8,10,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321209
  decide +kernel

theorem step389066 : Forces 13 101 14 [1,6,0,0,4,8,10,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389067 : Forces 13 101 14 [1,6,13,0,4,8,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step425401 : Forces 13 101 15 [1,6,0,13,4,8,10,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425402 : Forces 13 101 15 [1,6,14,13,4,8,10,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425403 : Forces 13 101 15 [1,6,0,13,4,8,10,9,11,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step389068 : Forces 13 101 14 [1,6,0,13,4,8,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step425401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389069 : Forces 13 101 14 [1,6,0,0,4,8,10,9,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321210 : Forces 13 101 13 [1,6,0,0,4,8,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step389066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389067⟩, step389068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227888 : Forces 13 101 12 [1,6,0,0,4,8,10,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321210
  decide +kernel

theorem step389070 : Forces 13 101 14 [1,6,0,0,4,8,10,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step389071 : Forces 13 101 14 [1,6,13,0,4,8,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step389072 : Forces 13 101 14 [1,6,0,13,4,8,10,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step389073 : Forces 13 101 14 [1,6,0,0,4,8,10,9,13,11,3,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step321211 : Forces 13 101 13 [1,6,0,0,4,8,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step389070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389071⟩, step389072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227889 : Forces 13 101 12 [1,6,0,0,4,8,10,9,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step321211
  decide +kernel

theorem step149424 : Forces 13 101 11 [1,6,0,0,4,8,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step227885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227886⟩, step227887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227888⟩, step227889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227890 : Forces 13 101 12 [1,6,0,0,4,8,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step389074 : Forces 13 101 14 [1,6,11,0,4,8,0,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389075 : Forces 13 101 14 [1,6,11,13,4,8,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step425404 : Forces 13 101 15 [1,6,11,0,4,8,13,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425405 : Forces 13 101 15 [1,6,11,14,4,8,13,9,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step425406 : Forces 13 101 15 [1,6,11,0,4,8,13,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step389076 : Forces 13 101 14 [1,6,11,0,4,8,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step425404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389077 : Forces 13 101 14 [1,6,11,0,4,8,0,9,10,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step321212 : Forces 13 101 13 [1,6,11,0,4,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step389074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389075⟩, True.intro⟩, True.intro⟩, step389076⟩, True.intro⟩, True.intro⟩, step389077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227891 : Forces 13 101 12 [1,6,11,0,4,8,0,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321212
  decide +kernel

theorem step389078 : Forces 13 101 14 [1,6,0,11,4,8,0,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389079 : Forces 13 101 14 [1,6,13,11,4,8,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step425407 : Forces 13 101 15 [1,6,0,11,4,8,13,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425408 : Forces 13 101 15 [1,6,14,11,4,8,13,9,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step425409 : Forces 13 101 15 [1,6,0,11,4,8,13,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step389080 : Forces 13 101 14 [1,6,0,11,4,8,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step425407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389081 : Forces 13 101 14 [1,6,0,11,4,8,0,9,10,13,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step321213 : Forces 13 101 13 [1,6,0,11,4,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step389078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389080⟩, True.intro⟩, True.intro⟩, step389081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227892 : Forces 13 101 12 [1,6,0,11,4,8,0,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step321213
  decide +kernel

theorem step227893 : Forces 13 101 12 [1,6,0,0,4,8,11,9,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step389082 : Forces 13 101 14 [1,6,0,0,4,8,0,9,10,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step389083 : Forces 13 101 14 [1,6,13,0,4,8,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step441924 : Forces 13 101 16 [1,6,0,13,4,8,0,9,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step441925 : Forces 13 101 16 [1,6,15,13,4,8,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step441926 : Forces 13 101 16 [1,6,0,13,4,8,15,9,10,11,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step425410 : Forces 13 101 15 [1,6,0,13,4,8,0,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step441924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389084 : Forces 13 101 14 [1,6,0,13,4,8,0,9,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425410
  decide +kernel

theorem step389085 : Forces 13 101 14 [1,6,0,0,4,8,13,9,10,11,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step321214 : Forces 13 101 13 [1,6,0,0,4,8,0,9,10,11,3,2] [] Required := by
  refine splitGap ?_ step389082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389083⟩, step389084⟩, True.intro⟩, True.intro⟩, step389085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227894 : Forces 13 101 12 [1,6,0,0,4,8,0,9,10,11,3,2] [] Required := by
  refine advance 4 6 ?_ step321214
  decide +kernel

theorem step149425 : Forces 13 101 11 [1,6,0,0,4,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step227890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227891⟩, step227892⟩, True.intro⟩, True.intro⟩, step227893⟩, True.intro⟩, True.intro⟩, step227894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149426 : Forces 13 101 11 [1,6,0,0,4,8,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step87498 : Forces 13 101 10 [1,6,0,0,4,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step149421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149422⟩, step149423⟩, True.intro⟩, True.intro⟩, step149424⟩, True.intro⟩, step149425⟩, step149426⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
