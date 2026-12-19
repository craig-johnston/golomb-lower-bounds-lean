import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step125124 : Forces 13 101 11 [1,3,9,0,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step125125 : Forces 13 101 11 [1,3,9,10,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step125126 : Forces 13 101 11 [1,3,9,0,5,10,7,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step199025 : Forces 13 101 12 [1,3,9,0,5,0,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step199026 : Forces 13 101 12 [1,3,9,11,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step199027 : Forces 13 101 12 [1,3,9,0,5,11,7,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step413977 : Forces 13 101 15 [1,3,9,0,5,0,7,10,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step413978 : Forces 13 101 15 [1,3,9,14,5,0,7,10,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step413979 : Forces 13 101 15 [1,3,9,0,5,14,7,10,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step436335 : Forces 13 101 16 [1,3,9,0,5,0,7,10,11,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436336 : Forces 13 101 16 [1,3,9,15,5,0,7,10,11,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step436337 : Forces 13 101 16 [1,3,9,0,5,15,7,10,11,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step413980 : Forces 13 101 15 [1,3,9,0,5,0,7,10,11,14,6,2] [] Required := by
  refine splitGap ?_ step436335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436336⟩, True.intro⟩, step436337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368651 : Forces 13 101 14 [1,3,9,0,5,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step413977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413978⟩, True.intro⟩, step413979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288763 : Forces 13 101 13 [1,3,9,0,5,0,7,10,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step368651
  decide +kernel

theorem step199028 : Forces 13 101 12 [1,3,9,0,5,0,7,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step288763
  decide +kernel

theorem step199029 : Forces 13 101 12 [1,3,9,0,5,0,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step125127 : Forces 13 101 11 [1,3,9,0,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step199025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199026⟩, True.intro⟩, step199027⟩, True.intro⟩, True.intro⟩, step199028⟩, step199029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199030 : Forces 13 101 12 [1,3,9,0,5,0,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step199031 : Forces 13 101 12 [1,3,9,11,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 5 [(1,p 0xc94a49325071e398a),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step413981 : Forces 13 101 15 [1,3,9,0,5,11,7,0,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step413982 : Forces 13 101 15 [1,3,9,14,5,11,7,0,10,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step436338 : Forces 13 101 16 [1,3,9,0,5,11,7,14,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436339 : Forces 13 101 16 [1,3,9,15,5,11,7,14,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step436340 : Forces 13 101 16 [1,3,9,0,5,11,7,14,10,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step413983 : Forces 13 101 15 [1,3,9,0,5,11,7,14,10,0,6,2] [] Required := by
  refine splitGap ?_ step436338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436341 : Forces 13 101 16 [1,3,9,0,5,11,7,0,10,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436342 : Forces 13 101 16 [1,3,9,15,5,11,7,0,10,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step436343 : Forces 13 101 16 [1,3,9,0,5,11,7,15,10,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step413984 : Forces 13 101 15 [1,3,9,0,5,11,7,0,10,14,6,2] [] Required := by
  refine splitGap ?_ step436341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368652 : Forces 13 101 14 [1,3,9,0,5,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step413981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413983⟩, True.intro⟩, step413984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288764 : Forces 13 101 13 [1,3,9,0,5,11,7,0,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step368652
  decide +kernel

theorem step199032 : Forces 13 101 12 [1,3,9,0,5,11,7,0,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step288764
  decide +kernel

theorem step413985 : Forces 13 101 15 [1,3,9,0,5,0,7,11,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step413986 : Forces 13 101 15 [1,3,9,14,5,0,7,11,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step413987 : Forces 13 101 15 [1,3,9,0,5,14,7,11,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step436344 : Forces 13 101 16 [1,3,9,0,5,0,7,11,10,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436345 : Forces 13 101 16 [1,3,9,15,5,0,7,11,10,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step436346 : Forces 13 101 16 [1,3,9,0,5,15,7,11,10,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step413988 : Forces 13 101 15 [1,3,9,0,5,0,7,11,10,14,6,2] [] Required := by
  refine splitGap ?_ step436344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436345⟩, True.intro⟩, step436346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368653 : Forces 13 101 14 [1,3,9,0,5,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step413985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413986⟩, True.intro⟩, step413987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288765 : Forces 13 101 13 [1,3,9,0,5,0,7,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step368653
  decide +kernel

theorem step199033 : Forces 13 101 12 [1,3,9,0,5,0,7,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step288765
  decide +kernel

theorem step413989 : Forces 13 101 15 [1,3,9,0,5,0,7,0,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step413990 : Forces 13 101 15 [1,3,9,14,5,0,7,0,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step413991 : Forces 13 101 15 [1,3,9,0,5,14,7,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step413992 : Forces 13 101 15 [1,3,9,0,5,0,7,14,10,11,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step368654 : Forces 13 101 14 [1,3,9,0,5,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step413989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413990⟩, True.intro⟩, step413991⟩, True.intro⟩, step413992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288766 : Forces 13 101 13 [1,3,9,0,5,0,7,0,10,11,6,2] [] Required := by
  refine advance 0 3 ?_ step368654
  decide +kernel

theorem step199034 : Forces 13 101 12 [1,3,9,0,5,0,7,0,10,11,6,2] [] Required := by
  refine advance 1 3 ?_ step288766
  decide +kernel

theorem step125128 : Forces 13 101 11 [1,3,9,0,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step199030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199031⟩, True.intro⟩, step199032⟩, True.intro⟩, step199033⟩, True.intro⟩, step199034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199035 : Forces 13 101 12 [1,3,9,0,5,0,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step199036 : Forces 13 101 12 [1,3,9,11,5,0,7,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step199037 : Forces 13 101 12 [1,3,9,0,5,11,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step199038 : Forces 13 101 12 [1,3,9,0,5,0,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step413993 : Forces 13 101 15 [1,3,9,0,5,0,7,0,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step413994 : Forces 13 101 15 [1,3,9,14,5,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step413995 : Forces 13 101 15 [1,3,9,0,5,14,7,0,11,10,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step413996 : Forces 13 101 15 [1,3,9,0,5,0,7,14,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step368655 : Forces 13 101 14 [1,3,9,0,5,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step413993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413994⟩, True.intro⟩, step413995⟩, True.intro⟩, step413996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288767 : Forces 13 101 13 [1,3,9,0,5,0,7,0,11,10,6,2] [] Required := by
  refine advance 0 3 ?_ step368655
  decide +kernel

theorem step199039 : Forces 13 101 12 [1,3,9,0,5,0,7,0,11,10,6,2] [] Required := by
  refine advance 1 3 ?_ step288767
  decide +kernel

theorem step125129 : Forces 13 101 11 [1,3,9,0,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step199035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199036⟩, True.intro⟩, step199037⟩, True.intro⟩, step199038⟩, step199039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68530 : Forces 13 101 10 [1,3,9,0,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step125124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125125⟩, True.intro⟩, step125126⟩, True.intro⟩, step125127⟩, step125128⟩, step125129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125130 : Forces 13 101 11 [1,3,0,9,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125131 : Forces 13 101 11 [1,3,10,9,5,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step199040 : Forces 13 101 12 [1,3,0,9,5,10,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step199041 : Forces 13 101 12 [1,3,11,9,5,10,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step288768 : Forces 13 101 13 [1,3,0,9,5,10,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288769 : Forces 13 101 13 [1,3,12,9,5,10,7,11,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step368656 : Forces 13 101 14 [1,3,0,9,5,10,7,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368657 : Forces 13 101 14 [1,3,13,9,5,10,7,11,12,0,6,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step368658 : Forces 13 101 14 [1,3,0,9,5,10,7,11,12,13,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step288770 : Forces 13 101 13 [1,3,0,9,5,10,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step368656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288771 : Forces 13 101 13 [1,3,0,9,5,10,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199042 : Forces 13 101 12 [1,3,0,9,5,10,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step288768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288770⟩, step288771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288772 : Forces 13 101 13 [1,3,0,9,5,10,7,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288773 : Forces 13 101 13 [1,3,12,9,5,10,7,0,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step368659 : Forces 13 101 14 [1,3,0,9,5,10,7,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368660 : Forces 13 101 14 [1,3,13,9,5,10,7,12,11,0,6,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step368661 : Forces 13 101 14 [1,3,0,9,5,10,7,12,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step288774 : Forces 13 101 13 [1,3,0,9,5,10,7,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step368659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288775 : Forces 13 101 13 [1,3,0,9,5,10,7,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step199043 : Forces 13 101 12 [1,3,0,9,5,10,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step288772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288774⟩, True.intro⟩, step288775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199044 : Forces 13 101 12 [1,3,0,9,5,10,7,0,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step125132 : Forces 13 101 11 [1,3,0,9,5,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step199040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199042⟩, step199043⟩, step199044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199045 : Forces 13 101 12 [1,3,0,9,5,0,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step199046 : Forces 13 101 12 [1,3,11,9,5,0,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step288776 : Forces 13 101 13 [1,3,0,9,5,11,7,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288777 : Forces 13 101 13 [1,3,12,9,5,11,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step368662 : Forces 13 101 14 [1,3,0,9,5,11,7,10,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368663 : Forces 13 101 14 [1,3,13,9,5,11,7,10,12,0,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step368664 : Forces 13 101 14 [1,3,0,9,5,11,7,10,12,13,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step288778 : Forces 13 101 13 [1,3,0,9,5,11,7,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step368662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288779 : Forces 13 101 13 [1,3,0,9,5,11,7,10,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step199047 : Forces 13 101 12 [1,3,0,9,5,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step288776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288778⟩, step288779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288780 : Forces 13 101 13 [1,3,0,9,5,0,7,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288781 : Forces 13 101 13 [1,3,12,9,5,0,7,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step288782 : Forces 13 101 13 [1,3,0,9,5,12,7,10,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step368665 : Forces 13 101 14 [1,3,0,9,5,0,7,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step368666 : Forces 13 101 14 [1,3,13,9,5,0,7,10,11,12,6,2] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step368667 : Forces 13 101 14 [1,3,0,9,5,13,7,10,11,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step288783 : Forces 13 101 13 [1,3,0,9,5,0,7,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step368665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368666⟩, True.intro⟩, True.intro⟩, step368667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199048 : Forces 13 101 12 [1,3,0,9,5,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step288780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288781⟩, True.intro⟩, True.intro⟩, step288782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199049 : Forces 13 101 12 [1,3,0,9,5,0,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step125133 : Forces 13 101 11 [1,3,0,9,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step199045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199046⟩, True.intro⟩, True.intro⟩, step199047⟩, True.intro⟩, True.intro⟩, step199048⟩, step199049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199050 : Forces 13 101 12 [1,3,0,9,5,0,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step199051 : Forces 13 101 12 [1,3,11,9,5,0,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step288784 : Forces 13 101 13 [1,3,0,9,5,11,7,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288785 : Forces 13 101 13 [1,3,12,9,5,11,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step368668 : Forces 13 101 14 [1,3,0,9,5,11,7,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368669 : Forces 13 101 14 [1,3,13,9,5,11,7,12,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step368670 : Forces 13 101 14 [1,3,0,9,5,11,7,12,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step288786 : Forces 13 101 13 [1,3,0,9,5,11,7,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step368668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288787 : Forces 13 101 13 [1,3,0,9,5,11,7,0,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step199052 : Forces 13 101 12 [1,3,0,9,5,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step288784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288786⟩, True.intro⟩, step288787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288788 : Forces 13 101 13 [1,3,0,9,5,0,7,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288789 : Forces 13 101 13 [1,3,12,9,5,0,7,11,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step368671 : Forces 13 101 14 [1,3,0,9,5,12,7,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368672 : Forces 13 101 14 [1,3,13,9,5,12,7,11,10,0,6,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step368673 : Forces 13 101 14 [1,3,0,9,5,12,7,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step288790 : Forces 13 101 13 [1,3,0,9,5,12,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step368671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288791 : Forces 13 101 13 [1,3,0,9,5,0,7,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199053 : Forces 13 101 12 [1,3,0,9,5,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step288788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288789⟩, True.intro⟩, True.intro⟩, step288790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288792 : Forces 13 101 13 [1,3,0,9,5,0,7,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288793 : Forces 13 101 13 [1,3,12,9,5,0,7,0,10,11,6,2] [] Required := by
  refine collision 1 5 8 12 29 ?_
  decide +kernel

theorem step288794 : Forces 13 101 13 [1,3,0,9,5,12,7,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step288795 : Forces 13 101 13 [1,3,0,9,5,0,7,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step199054 : Forces 13 101 12 [1,3,0,9,5,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step288792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288793⟩, True.intro⟩, True.intro⟩, step288794⟩, True.intro⟩, step288795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125134 : Forces 13 101 11 [1,3,0,9,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step199050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199051⟩, True.intro⟩, True.intro⟩, step199052⟩, True.intro⟩, step199053⟩, True.intro⟩, step199054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199055 : Forces 13 101 12 [1,3,0,9,5,0,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step199056 : Forces 13 101 12 [1,3,11,9,5,0,7,0,0,10,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step199057 : Forces 13 101 12 [1,3,0,9,5,11,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step199058 : Forces 13 101 12 [1,3,0,9,5,0,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step288796 : Forces 13 101 13 [1,3,0,9,5,0,7,0,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288797 : Forces 13 101 13 [1,3,12,9,5,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step368674 : Forces 13 101 14 [1,3,0,9,5,12,7,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step368675 : Forces 13 101 14 [1,3,13,9,5,12,7,0,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368676 : Forces 13 101 14 [1,3,0,9,5,12,7,13,11,10,6,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step288798 : Forces 13 101 13 [1,3,0,9,5,12,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step368674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368677 : Forces 13 101 14 [1,3,0,9,5,0,7,12,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step368678 : Forces 13 101 14 [1,3,13,9,5,0,7,12,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step368679 : Forces 13 101 14 [1,3,0,9,5,13,7,12,11,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step288799 : Forces 13 101 13 [1,3,0,9,5,0,7,12,11,10,6,2] [] Required := by
  refine splitGap ?_ step368677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368678⟩, True.intro⟩, True.intro⟩, step368679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199059 : Forces 13 101 12 [1,3,0,9,5,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step288796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288797⟩, True.intro⟩, True.intro⟩, step288798⟩, True.intro⟩, step288799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125135 : Forces 13 101 11 [1,3,0,9,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step199055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199056⟩, True.intro⟩, True.intro⟩, step199057⟩, True.intro⟩, step199058⟩, step199059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68531 : Forces 13 101 10 [1,3,0,9,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step125130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125131⟩, True.intro⟩, True.intro⟩, step125132⟩, True.intro⟩, step125133⟩, step125134⟩, step125135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125136 : Forces 13 101 11 [1,3,0,0,5,9,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step125137 : Forces 13 101 11 [1,3,10,0,5,9,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step199060 : Forces 13 101 12 [1,3,0,10,5,9,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step199061 : Forces 13 101 12 [1,3,11,10,5,9,7,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step288800 : Forces 13 101 13 [1,3,0,10,5,9,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288801 : Forces 13 101 13 [1,3,12,10,5,9,7,11,0,0,6,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step368680 : Forces 13 101 14 [1,3,0,10,5,9,7,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368681 : Forces 13 101 14 [1,3,13,10,5,9,7,11,12,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step368682 : Forces 13 101 14 [1,3,0,10,5,9,7,11,12,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step288802 : Forces 13 101 13 [1,3,0,10,5,9,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step368680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288803 : Forces 13 101 13 [1,3,0,10,5,9,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199062 : Forces 13 101 12 [1,3,0,10,5,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step288800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288802⟩, step288803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288804 : Forces 13 101 13 [1,3,0,10,5,9,7,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288805 : Forces 13 101 13 [1,3,12,10,5,9,7,0,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step368683 : Forces 13 101 14 [1,3,0,10,5,9,7,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368684 : Forces 13 101 14 [1,3,13,10,5,9,7,12,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step368685 : Forces 13 101 14 [1,3,0,10,5,9,7,12,11,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step288806 : Forces 13 101 13 [1,3,0,10,5,9,7,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step368683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288807 : Forces 13 101 13 [1,3,0,10,5,9,7,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step199063 : Forces 13 101 12 [1,3,0,10,5,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step288804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288806⟩, True.intro⟩, step288807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288808 : Forces 13 101 13 [1,3,0,10,5,9,7,0,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step288809 : Forces 13 101 13 [1,3,12,10,5,9,7,0,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step288810 : Forces 13 101 13 [1,3,0,10,5,9,7,12,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step288811 : Forces 13 101 13 [1,3,0,10,5,9,7,0,12,11,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step199064 : Forces 13 101 12 [1,3,0,10,5,9,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step288808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288810⟩, step288811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125138 : Forces 13 101 11 [1,3,0,10,5,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step199060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199062⟩, step199063⟩, step199064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199065 : Forces 13 101 12 [1,3,0,0,5,9,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step199066 : Forces 13 101 12 [1,3,11,0,5,9,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step199067 : Forces 13 101 12 [1,3,0,11,5,9,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step199068 : Forces 13 101 12 [1,3,0,0,5,9,7,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step199069 : Forces 13 101 12 [1,3,0,0,5,9,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step125139 : Forces 13 101 11 [1,3,0,0,5,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step199065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199066⟩, step199067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199068⟩, step199069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199070 : Forces 13 101 12 [1,3,0,0,5,9,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step199071 : Forces 13 101 12 [1,3,11,0,5,9,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step199072 : Forces 13 101 12 [1,3,0,11,5,9,7,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step199073 : Forces 13 101 12 [1,3,0,0,5,9,7,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step199074 : Forces 13 101 12 [1,3,0,0,5,9,7,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step125140 : Forces 13 101 11 [1,3,0,0,5,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step199070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199071⟩, step199072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199073⟩, True.intro⟩, step199074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125141 : Forces 13 101 11 [1,3,0,0,5,9,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step68532 : Forces 13 101 10 [1,3,0,0,5,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step125136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125137⟩, step125138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125139⟩, step125140⟩, step125141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125142 : Forces 13 101 11 [1,3,0,0,5,0,7,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step199075 : Forces 13 101 12 [1,3,10,0,5,0,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step199076 : Forces 13 101 12 [1,3,10,11,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step199077 : Forces 13 101 12 [1,3,10,0,5,11,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step288812 : Forces 13 101 13 [1,3,10,0,5,0,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step288813 : Forces 13 101 13 [1,3,10,12,5,0,7,9,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step436347 : Forces 13 101 16 [1,3,10,0,5,12,7,9,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436348 : Forces 13 101 16 [1,3,10,15,5,12,7,9,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step450601 : Forces 13 101 19 [1,3,10,0,5,12,7,9,11,15,6,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450602 : Forces 13 101 19 [1,3,10,18,5,12,7,9,11,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step449632 : Forces 13 101 18 [1,3,10,0,5,12,7,9,11,15,6,2] [] Required := by
  refine splitGap ?_ step450601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445902 : Forces 13 101 17 [1,3,10,0,5,12,7,9,11,15,6,2] [] Required := by
  refine advance 4 6 ?_ step449632
  decide +kernel

theorem step436349 : Forces 13 101 16 [1,3,10,0,5,12,7,9,11,15,6,2] [] Required := by
  refine advance 6 8 ?_ step445902
  decide +kernel

theorem step413997 : Forces 13 101 15 [1,3,10,0,5,12,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step436347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368686 : Forces 13 101 14 [1,3,10,0,5,12,7,9,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step413997
  decide +kernel

theorem step288814 : Forces 13 101 13 [1,3,10,0,5,12,7,9,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step368686
  decide +kernel

theorem step288815 : Forces 13 101 13 [1,3,10,0,5,0,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step199078 : Forces 13 101 12 [1,3,10,0,5,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step288812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288813⟩, True.intro⟩, step288814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288816 : Forces 13 101 13 [1,3,10,0,5,0,7,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step288817 : Forces 13 101 13 [1,3,10,12,5,0,7,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step288818 : Forces 13 101 13 [1,3,10,0,5,12,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step436350 : Forces 13 101 16 [1,3,10,0,5,0,7,9,12,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436351 : Forces 13 101 16 [1,3,10,15,5,0,7,9,12,11,6,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step436352 : Forces 13 101 16 [1,3,10,0,5,15,7,9,12,11,6,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step413998 : Forces 13 101 15 [1,3,10,0,5,0,7,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step436350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436351⟩, True.intro⟩, step436352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368687 : Forces 13 101 14 [1,3,10,0,5,0,7,9,12,11,6,2] [] Required := by
  refine advance 0 3 ?_ step413998
  decide +kernel

theorem step288819 : Forces 13 101 13 [1,3,10,0,5,0,7,9,12,11,6,2] [] Required := by
  refine advance 1 3 ?_ step368687
  decide +kernel

theorem step199079 : Forces 13 101 12 [1,3,10,0,5,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step288816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288817⟩, True.intro⟩, step288818⟩, True.intro⟩, True.intro⟩, step288819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125143 : Forces 13 101 11 [1,3,10,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step199075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199076⟩, True.intro⟩, step199077⟩, True.intro⟩, True.intro⟩, step199078⟩, step199079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199080 : Forces 13 101 12 [1,3,0,10,5,0,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step199081 : Forces 13 101 12 [1,3,11,10,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step199082 : Forces 13 101 12 [1,3,0,10,5,11,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step288820 : Forces 13 101 13 [1,3,0,10,5,0,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288821 : Forces 13 101 13 [1,3,12,10,5,0,7,9,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step288822 : Forces 13 101 13 [1,3,0,10,5,12,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step288823 : Forces 13 101 13 [1,3,0,10,5,0,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step199083 : Forces 13 101 12 [1,3,0,10,5,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step288820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288821⟩, True.intro⟩, True.intro⟩, step288822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288824 : Forces 13 101 13 [1,3,0,10,5,0,7,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288825 : Forces 13 101 13 [1,3,12,10,5,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step288826 : Forces 13 101 13 [1,3,0,10,5,12,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step368688 : Forces 13 101 14 [1,3,0,10,5,0,7,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step368689 : Forces 13 101 14 [1,3,13,10,5,0,7,9,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368690 : Forces 13 101 14 [1,3,0,10,5,13,7,9,12,11,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step288827 : Forces 13 101 13 [1,3,0,10,5,0,7,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step368688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368689⟩, True.intro⟩, True.intro⟩, step368690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199084 : Forces 13 101 12 [1,3,0,10,5,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step288824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288825⟩, True.intro⟩, True.intro⟩, step288826⟩, True.intro⟩, True.intro⟩, step288827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125144 : Forces 13 101 11 [1,3,0,10,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step199080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199081⟩, True.intro⟩, True.intro⟩, step199082⟩, True.intro⟩, True.intro⟩, step199083⟩, step199084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199085 : Forces 13 101 12 [1,3,0,0,5,10,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step199086 : Forces 13 101 12 [1,3,11,0,5,10,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step199087 : Forces 13 101 12 [1,3,0,11,5,10,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step288828 : Forces 13 101 13 [1,3,0,0,5,10,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288829 : Forces 13 101 13 [1,3,12,0,5,10,7,9,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step288830 : Forces 13 101 13 [1,3,0,12,5,10,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step288831 : Forces 13 101 13 [1,3,0,0,5,10,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step199088 : Forces 13 101 12 [1,3,0,0,5,10,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step288828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288829⟩, step288830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199089 : Forces 13 101 12 [1,3,0,0,5,10,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step125145 : Forces 13 101 11 [1,3,0,0,5,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step199085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199086⟩, step199087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199088⟩, step199089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199090 : Forces 13 101 12 [1,3,0,0,5,0,7,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step288832 : Forces 13 101 13 [1,3,11,0,5,0,7,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step288833 : Forces 13 101 13 [1,3,11,12,5,0,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step288834 : Forces 13 101 13 [1,3,11,0,5,12,7,9,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step368691 : Forces 13 101 14 [1,3,11,0,5,0,7,9,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step368692 : Forces 13 101 14 [1,3,11,13,5,0,7,9,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step368693 : Forces 13 101 14 [1,3,11,0,5,13,7,9,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step288835 : Forces 13 101 13 [1,3,11,0,5,0,7,9,10,12,6,2] [] Required := by
  refine splitGap ?_ step368691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368692⟩, True.intro⟩, step368693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199091 : Forces 13 101 12 [1,3,11,0,5,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step288832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288833⟩, True.intro⟩, step288834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199092 : Forces 13 101 12 [1,3,0,11,5,0,7,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step199093 : Forces 13 101 12 [1,3,0,0,5,11,7,9,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step199094 : Forces 13 101 12 [1,3,0,0,5,0,7,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step125146 : Forces 13 101 11 [1,3,0,0,5,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step199090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199091⟩, step199092⟩, True.intro⟩, step199093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125147 : Forces 13 101 11 [1,3,0,0,5,0,7,9,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step68533 : Forces 13 101 10 [1,3,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step125142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125143⟩, step125144⟩, True.intro⟩, step125145⟩, True.intro⟩, True.intro⟩, step125146⟩, step125147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125148 : Forces 13 101 11 [1,3,0,0,5,0,7,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step199095 : Forces 13 101 12 [1,3,10,0,5,0,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step199096 : Forces 13 101 12 [1,3,10,11,5,0,7,0,9,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step288836 : Forces 13 101 13 [1,3,10,0,5,11,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step288837 : Forces 13 101 13 [1,3,10,12,5,11,7,0,9,0,6,2] [] Required := by
  refine priced 10001 [(256,p 0xc98a49929071283094144208),(770,p 0x32629254941c420c),(2051,p 0xa5284210)] ?_
  decide +kernel

theorem step436353 : Forces 13 101 16 [1,3,10,0,5,11,7,12,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436354 : Forces 13 101 16 [1,3,10,15,5,11,7,12,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step436355 : Forces 13 101 16 [1,3,10,0,5,11,7,12,9,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step413999 : Forces 13 101 15 [1,3,10,0,5,11,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step436353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368694 : Forces 13 101 14 [1,3,10,0,5,11,7,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step413999
  decide +kernel

theorem step288838 : Forces 13 101 13 [1,3,10,0,5,11,7,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step368694
  decide +kernel

theorem step288839 : Forces 13 101 13 [1,3,10,0,5,11,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step199097 : Forces 13 101 12 [1,3,10,0,5,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step288836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288838⟩, True.intro⟩, step288839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288840 : Forces 13 101 13 [1,3,10,0,5,0,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step288841 : Forces 13 101 13 [1,3,10,12,5,0,7,11,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step436356 : Forces 13 101 16 [1,3,10,0,5,12,7,11,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436357 : Forces 13 101 16 [1,3,10,15,5,12,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step436358 : Forces 13 101 16 [1,3,10,0,5,12,7,11,9,15,6,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step414000 : Forces 13 101 15 [1,3,10,0,5,12,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step436356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368695 : Forces 13 101 14 [1,3,10,0,5,12,7,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step414000
  decide +kernel

theorem step288842 : Forces 13 101 13 [1,3,10,0,5,12,7,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step368695
  decide +kernel

theorem step288843 : Forces 13 101 13 [1,3,10,0,5,0,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step199098 : Forces 13 101 12 [1,3,10,0,5,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step288840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288841⟩, True.intro⟩, step288842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288844 : Forces 13 101 13 [1,3,10,0,5,0,7,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step288845 : Forces 13 101 13 [1,3,10,12,5,0,7,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step288846 : Forces 13 101 13 [1,3,10,0,5,12,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step288847 : Forces 13 101 13 [1,3,10,0,5,0,7,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step199099 : Forces 13 101 12 [1,3,10,0,5,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step288844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288845⟩, True.intro⟩, step288846⟩, True.intro⟩, step288847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125149 : Forces 13 101 11 [1,3,10,0,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step199095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199096⟩, True.intro⟩, step199097⟩, True.intro⟩, step199098⟩, True.intro⟩, step199099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199100 : Forces 13 101 12 [1,3,0,10,5,0,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step199101 : Forces 13 101 12 [1,3,11,10,5,0,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step288848 : Forces 13 101 13 [1,3,0,10,5,11,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288849 : Forces 13 101 13 [1,3,12,10,5,11,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step368696 : Forces 13 101 14 [1,3,0,10,5,11,7,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368697 : Forces 13 101 14 [1,3,13,10,5,11,7,12,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step368698 : Forces 13 101 14 [1,3,0,10,5,11,7,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step288850 : Forces 13 101 13 [1,3,0,10,5,11,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step368696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288851 : Forces 13 101 13 [1,3,0,10,5,11,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step199102 : Forces 13 101 12 [1,3,0,10,5,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step288848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288850⟩, True.intro⟩, step288851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288852 : Forces 13 101 13 [1,3,0,10,5,0,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288853 : Forces 13 101 13 [1,3,12,10,5,0,7,11,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step288854 : Forces 13 101 13 [1,3,0,10,5,12,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step288855 : Forces 13 101 13 [1,3,0,10,5,0,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step199103 : Forces 13 101 12 [1,3,0,10,5,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step288852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288853⟩, True.intro⟩, True.intro⟩, step288854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288856 : Forces 13 101 13 [1,3,0,10,5,0,7,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288857 : Forces 13 101 13 [1,3,12,10,5,0,7,0,9,11,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step288858 : Forces 13 101 13 [1,3,0,10,5,12,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step288859 : Forces 13 101 13 [1,3,0,10,5,0,7,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step199104 : Forces 13 101 12 [1,3,0,10,5,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step288856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288857⟩, True.intro⟩, True.intro⟩, step288858⟩, True.intro⟩, step288859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125150 : Forces 13 101 11 [1,3,0,10,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step199100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199101⟩, True.intro⟩, True.intro⟩, step199102⟩, True.intro⟩, step199103⟩, True.intro⟩, step199104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199105 : Forces 13 101 12 [1,3,0,0,5,10,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step199106 : Forces 13 101 12 [1,3,11,0,5,10,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step288860 : Forces 13 101 13 [1,3,0,11,5,10,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288861 : Forces 13 101 13 [1,3,12,11,5,10,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step368699 : Forces 13 101 14 [1,3,0,11,5,10,7,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368700 : Forces 13 101 14 [1,3,13,11,5,10,7,12,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step368701 : Forces 13 101 14 [1,3,0,11,5,10,7,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step288862 : Forces 13 101 13 [1,3,0,11,5,10,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step368699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368702 : Forces 13 101 14 [1,3,0,11,5,10,7,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step368703 : Forces 13 101 14 [1,3,13,11,5,10,7,0,9,12,6,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step368704 : Forces 13 101 14 [1,3,0,11,5,10,7,13,9,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step288863 : Forces 13 101 13 [1,3,0,11,5,10,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step368702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199107 : Forces 13 101 12 [1,3,0,11,5,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step288860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288862⟩, True.intro⟩, step288863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288864 : Forces 13 101 13 [1,3,0,0,5,10,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288865 : Forces 13 101 13 [1,3,12,0,5,10,7,11,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288866 : Forces 13 101 13 [1,3,0,12,5,10,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step288867 : Forces 13 101 13 [1,3,0,0,5,10,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step199108 : Forces 13 101 12 [1,3,0,0,5,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step288864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288865⟩, step288866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199109 : Forces 13 101 12 [1,3,0,0,5,10,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step125151 : Forces 13 101 11 [1,3,0,0,5,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step199105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199106⟩, step199107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199108⟩, True.intro⟩, step199109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199110 : Forces 13 101 12 [1,3,0,0,5,0,7,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step288868 : Forces 13 101 13 [1,3,11,0,5,0,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step288869 : Forces 13 101 13 [1,3,11,12,5,0,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step288870 : Forces 13 101 13 [1,3,11,0,5,12,7,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step368705 : Forces 13 101 14 [1,3,11,0,5,0,7,10,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step368706 : Forces 13 101 14 [1,3,11,13,5,0,7,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step368707 : Forces 13 101 14 [1,3,11,0,5,13,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step288871 : Forces 13 101 13 [1,3,11,0,5,0,7,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step368705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368706⟩, True.intro⟩, step368707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199111 : Forces 13 101 12 [1,3,11,0,5,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step288868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288869⟩, True.intro⟩, step288870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288872 : Forces 13 101 13 [1,3,0,11,5,0,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288873 : Forces 13 101 13 [1,3,12,11,5,0,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step288874 : Forces 13 101 13 [1,3,0,11,5,12,7,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step368708 : Forces 13 101 14 [1,3,0,11,5,0,7,10,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step368709 : Forces 13 101 14 [1,3,13,11,5,0,7,10,9,12,6,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step368710 : Forces 13 101 14 [1,3,0,11,5,13,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step288875 : Forces 13 101 13 [1,3,0,11,5,0,7,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step368708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368709⟩, True.intro⟩, True.intro⟩, step368710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199112 : Forces 13 101 12 [1,3,0,11,5,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step288872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288873⟩, True.intro⟩, True.intro⟩, step288874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288876 : Forces 13 101 13 [1,3,0,0,5,11,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288877 : Forces 13 101 13 [1,3,12,0,5,11,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step288878 : Forces 13 101 13 [1,3,0,12,5,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step288879 : Forces 13 101 13 [1,3,0,0,5,11,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step199113 : Forces 13 101 12 [1,3,0,0,5,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step288876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288877⟩, step288878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199114 : Forces 13 101 12 [1,3,0,0,5,0,7,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step125152 : Forces 13 101 11 [1,3,0,0,5,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step199110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199111⟩, step199112⟩, True.intro⟩, step199113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199115 : Forces 13 101 12 [1,3,0,0,5,0,7,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step288880 : Forces 13 101 13 [1,3,11,0,5,0,7,0,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step288881 : Forces 13 101 13 [1,3,11,12,5,0,7,0,9,10,6,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step288882 : Forces 13 101 13 [1,3,11,0,5,12,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step288883 : Forces 13 101 13 [1,3,11,0,5,0,7,12,9,10,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step199116 : Forces 13 101 12 [1,3,11,0,5,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step288880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288881⟩, True.intro⟩, step288882⟩, True.intro⟩, step288883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199117 : Forces 13 101 12 [1,3,0,11,5,0,7,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step199118 : Forces 13 101 12 [1,3,0,0,5,11,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step199119 : Forces 13 101 12 [1,3,0,0,5,0,7,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step125153 : Forces 13 101 11 [1,3,0,0,5,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step199115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199116⟩, step199117⟩, True.intro⟩, step199118⟩, True.intro⟩, step199119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68534 : Forces 13 101 10 [1,3,0,0,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step125148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125149⟩, step125150⟩, True.intro⟩, step125151⟩, True.intro⟩, step125152⟩, True.intro⟩, step125153⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
