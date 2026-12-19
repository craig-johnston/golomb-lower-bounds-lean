import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step139853 : Forces 13 101 11 [1,4,8,0,6,0,3,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step139854 : Forces 13 101 11 [1,4,8,10,6,0,3,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step139855 : Forces 13 101 11 [1,4,8,0,6,10,3,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step139856 : Forces 13 101 11 [1,4,8,0,6,0,3,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step217156 : Forces 13 101 12 [1,4,8,0,6,0,3,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step217157 : Forces 13 101 12 [1,4,8,11,6,0,3,0,10,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c89062873103186),(1053,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step217158 : Forces 13 101 12 [1,4,8,0,6,11,3,0,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step439601 : Forces 13 101 16 [1,4,8,0,6,0,3,11,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step439602 : Forces 13 101 16 [1,4,8,15,6,0,3,11,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step439603 : Forces 13 101 16 [1,4,8,0,6,15,3,11,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step439604 : Forces 13 101 16 [1,4,8,0,6,0,3,11,10,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step420875 : Forces 13 101 15 [1,4,8,0,6,0,3,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step439601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439602⟩, True.intro⟩, step439603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381710 : Forces 13 101 14 [1,4,8,0,6,0,3,11,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step420875
  decide +kernel

theorem step310120 : Forces 13 101 13 [1,4,8,0,6,0,3,11,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step381710
  decide +kernel

theorem step217159 : Forces 13 101 12 [1,4,8,0,6,0,3,11,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step310120
  decide +kernel

theorem step420876 : Forces 13 101 15 [1,4,8,0,6,0,3,0,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step420877 : Forces 13 101 15 [1,4,8,14,6,0,3,0,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step420878 : Forces 13 101 15 [1,4,8,0,6,14,3,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step439605 : Forces 13 101 16 [1,4,8,0,6,0,3,14,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439606 : Forces 13 101 16 [1,4,8,15,6,0,3,14,10,11,7,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step439607 : Forces 13 101 16 [1,4,8,0,6,15,3,14,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step420879 : Forces 13 101 15 [1,4,8,0,6,0,3,14,10,11,7,2] [] Required := by
  refine splitGap ?_ step439605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439606⟩, True.intro⟩, step439607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381711 : Forces 13 101 14 [1,4,8,0,6,0,3,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step420876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420877⟩, True.intro⟩, step420878⟩, True.intro⟩, step420879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310121 : Forces 13 101 13 [1,4,8,0,6,0,3,0,10,11,7,2] [] Required := by
  refine advance 0 3 ?_ step381711
  decide +kernel

theorem step217160 : Forces 13 101 12 [1,4,8,0,6,0,3,0,10,11,7,2] [] Required := by
  refine advance 1 3 ?_ step310121
  decide +kernel

theorem step139857 : Forces 13 101 11 [1,4,8,0,6,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step217156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217157⟩, True.intro⟩, step217158⟩, True.intro⟩, step217159⟩, True.intro⟩, step217160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217161 : Forces 13 101 12 [1,4,8,0,6,0,3,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step217162 : Forces 13 101 12 [1,4,8,11,6,0,3,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step217163 : Forces 13 101 12 [1,4,8,0,6,11,3,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step217164 : Forces 13 101 12 [1,4,8,0,6,0,3,11,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step420880 : Forces 13 101 15 [1,4,8,0,6,0,3,0,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step420881 : Forces 13 101 15 [1,4,8,14,6,0,3,0,11,10,7,2] [] Required := by
  refine collision 2 5 8 11 28 ?_
  decide +kernel

theorem step420882 : Forces 13 101 15 [1,4,8,0,6,14,3,0,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step420883 : Forces 13 101 15 [1,4,8,0,6,0,3,14,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step381712 : Forces 13 101 14 [1,4,8,0,6,0,3,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step420880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420881⟩, True.intro⟩, step420882⟩, True.intro⟩, step420883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310122 : Forces 13 101 13 [1,4,8,0,6,0,3,0,11,10,7,2] [] Required := by
  refine advance 0 3 ?_ step381712
  decide +kernel

theorem step217165 : Forces 13 101 12 [1,4,8,0,6,0,3,0,11,10,7,2] [] Required := by
  refine advance 1 3 ?_ step310122
  decide +kernel

theorem step139858 : Forces 13 101 11 [1,4,8,0,6,0,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step217161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217162⟩, True.intro⟩, step217163⟩, True.intro⟩, step217164⟩, step217165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79453 : Forces 13 101 10 [1,4,8,0,6,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step139853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139854⟩, True.intro⟩, step139855⟩, True.intro⟩, step139856⟩, step139857⟩, step139858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37769 : Forces 13 101 9 [1,4,8,0,6,0,3,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79453
  decide +kernel

theorem step139859 : Forces 13 101 11 [1,4,0,8,6,0,3,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139860 : Forces 13 101 11 [1,4,10,8,6,0,3,0,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step217166 : Forces 13 101 12 [1,4,0,8,6,10,3,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step217167 : Forces 13 101 12 [1,4,11,8,6,10,3,0,0,0,7,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step217168 : Forces 13 101 12 [1,4,0,8,6,10,3,11,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step310123 : Forces 13 101 13 [1,4,0,8,6,10,3,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310124 : Forces 13 101 13 [1,4,12,8,6,10,3,0,11,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step310125 : Forces 13 101 13 [1,4,0,8,6,10,3,12,11,0,7,2] [] Required := by
  refine priced 10005 [(381,p 0x326292314818a38a518528a3c718838c2),(286,p 0xc98a48a520528e3c718838c2),(2381,p 0x5294)] ?_
  decide +kernel

theorem step310126 : Forces 13 101 13 [1,4,0,8,6,10,3,0,11,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step217169 : Forces 13 101 12 [1,4,0,8,6,10,3,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step310123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310125⟩, True.intro⟩, step310126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310127 : Forces 13 101 13 [1,4,0,8,6,10,3,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step310128 : Forces 13 101 13 [1,4,12,8,6,10,3,0,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step310129 : Forces 13 101 13 [1,4,0,8,6,10,3,12,0,11,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step439608 : Forces 13 101 16 [1,4,0,8,6,10,3,0,12,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step439609 : Forces 13 101 16 [1,4,15,8,6,10,3,0,12,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step439610 : Forces 13 101 16 [1,4,0,8,6,10,3,15,12,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step420884 : Forces 13 101 15 [1,4,0,8,6,10,3,0,12,11,7,2] [] Required := by
  refine splitGap ?_ step439608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381713 : Forces 13 101 14 [1,4,0,8,6,10,3,0,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step420884
  decide +kernel

theorem step310130 : Forces 13 101 13 [1,4,0,8,6,10,3,0,12,11,7,2] [] Required := by
  refine advance 5 7 ?_ step381713
  decide +kernel

theorem step217170 : Forces 13 101 12 [1,4,0,8,6,10,3,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step310127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310129⟩, step310130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139861 : Forces 13 101 11 [1,4,0,8,6,10,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step217166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217168⟩, step217169⟩, step217170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217171 : Forces 13 101 12 [1,4,0,8,6,0,3,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step217172 : Forces 13 101 12 [1,4,11,8,6,0,3,10,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step217173 : Forces 13 101 12 [1,4,0,8,6,11,3,10,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step310131 : Forces 13 101 13 [1,4,0,8,6,0,3,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310132 : Forces 13 101 13 [1,4,12,8,6,0,3,10,11,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step310133 : Forces 13 101 13 [1,4,0,8,6,12,3,10,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step310134 : Forces 13 101 13 [1,4,0,8,6,0,3,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step217174 : Forces 13 101 12 [1,4,0,8,6,0,3,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step310131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310132⟩, True.intro⟩, True.intro⟩, step310133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310135 : Forces 13 101 13 [1,4,0,8,6,0,3,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310136 : Forces 13 101 13 [1,4,12,8,6,0,3,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step310137 : Forces 13 101 13 [1,4,0,8,6,12,3,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step439611 : Forces 13 101 16 [1,4,0,8,6,0,3,10,12,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step439612 : Forces 13 101 16 [1,4,15,8,6,0,3,10,12,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step439613 : Forces 13 101 16 [1,4,0,8,6,15,3,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step420885 : Forces 13 101 15 [1,4,0,8,6,0,3,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step439611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439612⟩, True.intro⟩, True.intro⟩, step439613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381714 : Forces 13 101 14 [1,4,0,8,6,0,3,10,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step420885
  decide +kernel

theorem step310138 : Forces 13 101 13 [1,4,0,8,6,0,3,10,12,11,7,2] [] Required := by
  refine advance 6 8 ?_ step381714
  decide +kernel

theorem step217175 : Forces 13 101 12 [1,4,0,8,6,0,3,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step310135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310136⟩, True.intro⟩, True.intro⟩, step310137⟩, True.intro⟩, True.intro⟩, step310138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139862 : Forces 13 101 11 [1,4,0,8,6,0,3,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step217171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217172⟩, True.intro⟩, True.intro⟩, step217173⟩, True.intro⟩, True.intro⟩, step217174⟩, step217175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217176 : Forces 13 101 12 [1,4,0,8,6,0,3,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217177 : Forces 13 101 12 [1,4,11,8,6,0,3,0,10,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c89062873103186),(1053,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step217178 : Forces 13 101 12 [1,4,0,8,6,11,3,0,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step217179 : Forces 13 101 12 [1,4,0,8,6,0,3,11,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step310139 : Forces 13 101 13 [1,4,0,8,6,0,3,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310140 : Forces 13 101 13 [1,4,12,8,6,0,3,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step310141 : Forces 13 101 13 [1,4,0,8,6,12,3,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step381715 : Forces 13 101 14 [1,4,0,8,6,0,3,12,10,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step381716 : Forces 13 101 14 [1,4,13,8,6,0,3,12,10,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step381717 : Forces 13 101 14 [1,4,0,8,6,13,3,12,10,11,7,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step310142 : Forces 13 101 13 [1,4,0,8,6,0,3,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step381715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381716⟩, True.intro⟩, True.intro⟩, step381717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217180 : Forces 13 101 12 [1,4,0,8,6,0,3,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step310139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310140⟩, True.intro⟩, True.intro⟩, step310141⟩, True.intro⟩, step310142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139863 : Forces 13 101 11 [1,4,0,8,6,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step217176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217177⟩, True.intro⟩, True.intro⟩, step217178⟩, True.intro⟩, step217179⟩, True.intro⟩, step217180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217181 : Forces 13 101 12 [1,4,0,8,6,0,3,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217182 : Forces 13 101 12 [1,4,11,8,6,0,3,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step217183 : Forces 13 101 12 [1,4,0,8,6,11,3,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step217184 : Forces 13 101 12 [1,4,0,8,6,0,3,11,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step310143 : Forces 13 101 13 [1,4,0,8,6,0,3,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310144 : Forces 13 101 13 [1,4,12,8,6,0,3,0,11,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step310145 : Forces 13 101 13 [1,4,0,8,6,12,3,0,11,10,7,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step381718 : Forces 13 101 14 [1,4,0,8,6,0,3,12,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step381719 : Forces 13 101 14 [1,4,13,8,6,0,3,12,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step381720 : Forces 13 101 14 [1,4,0,8,6,13,3,12,11,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step310146 : Forces 13 101 13 [1,4,0,8,6,0,3,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step381718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381719⟩, True.intro⟩, True.intro⟩, step381720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217185 : Forces 13 101 12 [1,4,0,8,6,0,3,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step310143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310144⟩, True.intro⟩, True.intro⟩, step310145⟩, True.intro⟩, step310146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139864 : Forces 13 101 11 [1,4,0,8,6,0,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step217181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217182⟩, True.intro⟩, True.intro⟩, step217183⟩, True.intro⟩, step217184⟩, step217185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79454 : Forces 13 101 10 [1,4,0,8,6,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step139859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139860⟩, True.intro⟩, True.intro⟩, step139861⟩, True.intro⟩, step139862⟩, step139863⟩, step139864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37770 : Forces 13 101 9 [1,4,0,8,6,0,3,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79454
  decide +kernel

theorem step139865 : Forces 13 101 11 [1,4,0,0,6,8,3,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step139866 : Forces 13 101 11 [1,4,10,0,6,8,3,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step310147 : Forces 13 101 13 [1,4,0,10,6,8,3,0,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step310148 : Forces 13 101 13 [1,4,12,10,6,8,3,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step310149 : Forces 13 101 13 [1,4,0,10,6,8,3,12,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x195494a04a4e24318818c2)] ?_
  decide +kernel

theorem step381721 : Forces 13 101 14 [1,4,0,10,6,8,3,0,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381722 : Forces 13 101 14 [1,4,13,10,6,8,3,0,12,0,7,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step381723 : Forces 13 101 14 [1,4,0,10,6,8,3,13,12,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step439614 : Forces 13 101 16 [1,4,0,10,6,8,3,0,12,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step439615 : Forces 13 101 16 [1,4,15,10,6,8,3,0,12,13,7,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step439616 : Forces 13 101 16 [1,4,0,10,6,8,3,15,12,13,7,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step420886 : Forces 13 101 15 [1,4,0,10,6,8,3,0,12,13,7,2] [] Required := by
  refine splitGap ?_ step439614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381724 : Forces 13 101 14 [1,4,0,10,6,8,3,0,12,13,7,2] [] Required := by
  refine advance 4 6 ?_ step420886
  decide +kernel

theorem step310150 : Forces 13 101 13 [1,4,0,10,6,8,3,0,12,0,7,2] [] Required := by
  refine splitGap ?_ step381721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381723⟩, True.intro⟩, step381724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381725 : Forces 13 101 14 [1,4,0,10,6,8,3,0,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step381726 : Forces 13 101 14 [1,4,13,10,6,8,3,0,0,12,7,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step381727 : Forces 13 101 14 [1,4,0,10,6,8,3,13,0,12,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step439617 : Forces 13 101 16 [1,4,0,10,6,8,3,0,13,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step439618 : Forces 13 101 16 [1,4,15,10,6,8,3,0,13,12,7,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step439619 : Forces 13 101 16 [1,4,0,10,6,8,3,15,13,12,7,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step420887 : Forces 13 101 15 [1,4,0,10,6,8,3,0,13,12,7,2] [] Required := by
  refine splitGap ?_ step439617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381728 : Forces 13 101 14 [1,4,0,10,6,8,3,0,13,12,7,2] [] Required := by
  refine advance 4 6 ?_ step420887
  decide +kernel

theorem step310151 : Forces 13 101 13 [1,4,0,10,6,8,3,0,0,12,7,2] [] Required := by
  refine splitGap ?_ step381725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381727⟩, step381728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217186 : Forces 13 101 12 [1,4,0,10,6,8,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step310147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310149⟩, step310150⟩, step310151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139867 : Forces 13 101 11 [1,4,0,10,6,8,3,0,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step217186
  decide +kernel

theorem step139868 : Forces 13 101 11 [1,4,0,0,6,8,3,10,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938d24318818c2)] ?_
  decide +kernel

theorem step310152 : Forces 13 101 13 [1,4,0,0,6,8,3,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step310153 : Forces 13 101 13 [1,4,12,0,6,8,3,0,10,0,7,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step381729 : Forces 13 101 14 [1,4,0,12,6,8,3,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381730 : Forces 13 101 14 [1,4,13,12,6,8,3,0,10,0,7,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step381731 : Forces 13 101 14 [1,4,0,12,6,8,3,13,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step439620 : Forces 13 101 16 [1,4,0,12,6,8,3,0,10,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step439621 : Forces 13 101 16 [1,4,15,12,6,8,3,0,10,13,7,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step439622 : Forces 13 101 16 [1,4,0,12,6,8,3,15,10,13,7,2] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step420888 : Forces 13 101 15 [1,4,0,12,6,8,3,0,10,13,7,2] [] Required := by
  refine splitGap ?_ step439620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381732 : Forces 13 101 14 [1,4,0,12,6,8,3,0,10,13,7,2] [] Required := by
  refine advance 4 6 ?_ step420888
  decide +kernel

theorem step310154 : Forces 13 101 13 [1,4,0,12,6,8,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step381729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381731⟩, True.intro⟩, step381732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381733 : Forces 13 101 14 [1,4,0,0,6,8,3,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step381734 : Forces 13 101 14 [1,4,13,0,6,8,3,12,10,0,7,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step381735 : Forces 13 101 14 [1,4,0,13,6,8,3,12,10,0,7,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step381736 : Forces 13 101 14 [1,4,0,0,6,8,3,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step310155 : Forces 13 101 13 [1,4,0,0,6,8,3,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step381733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381734⟩, step381735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381737 : Forces 13 101 14 [1,4,0,0,6,8,3,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step381738 : Forces 13 101 14 [1,4,13,0,6,8,3,0,10,12,7,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step381739 : Forces 13 101 14 [1,4,0,13,6,8,3,0,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step381740 : Forces 13 101 14 [1,4,0,0,6,8,3,13,10,12,7,2] [] Required := by
  refine priced 3 [(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step310156 : Forces 13 101 13 [1,4,0,0,6,8,3,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step381737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381738⟩, step381739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217187 : Forces 13 101 12 [1,4,0,0,6,8,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step310152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310153⟩, step310154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310155⟩, True.intro⟩, step310156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139869 : Forces 13 101 11 [1,4,0,0,6,8,3,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step217187
  decide +kernel

theorem step139870 : Forces 13 101 11 [1,4,0,0,6,8,3,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step79455 : Forces 13 101 10 [1,4,0,0,6,8,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step139865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139866⟩, step139867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139868⟩, step139869⟩, step139870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37771 : Forces 13 101 9 [1,4,0,0,6,8,3,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79455
  decide +kernel

theorem step139871 : Forces 13 101 11 [1,4,0,0,6,0,3,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step310157 : Forces 13 101 13 [1,4,10,0,6,0,3,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step381741 : Forces 13 101 14 [1,4,10,12,6,0,3,8,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step381742 : Forces 13 101 14 [1,4,10,12,6,13,3,8,0,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step447321 : Forces 13 101 17 [1,4,10,12,6,0,3,8,13,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step447322 : Forces 13 101 17 [1,4,10,12,6,16,3,8,13,0,7,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step450030 : Forces 13 101 18 [1,4,10,12,6,0,3,8,13,16,7,2] [17] Required := by
  refine priced 18 [(1,p 0x4c83143988),(1,p 0x4473143188),(1,p 0x1e318a)] ?_
  decide +kernel

theorem step450031 : Forces 13 101 18 [1,4,10,12,6,17,3,8,13,16,7,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step447323 : Forces 13 101 17 [1,4,10,12,6,0,3,8,13,16,7,2] [] Required := by
  refine splitGap ?_ step450030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439623 : Forces 13 101 16 [1,4,10,12,6,0,3,8,13,0,7,2] [] Required := by
  refine splitGap ?_ step447321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420889 : Forces 13 101 15 [1,4,10,12,6,0,3,8,13,0,7,2] [] Required := by
  refine advance 0 3 ?_ step439623
  decide +kernel

theorem step381743 : Forces 13 101 14 [1,4,10,12,6,0,3,8,13,0,7,2] [] Required := by
  refine advance 1 3 ?_ step420889
  decide +kernel

theorem step381744 : Forces 13 101 14 [1,4,10,12,6,0,3,8,0,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step310158 : Forces 13 101 13 [1,4,10,12,6,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step381741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381742⟩, True.intro⟩, True.intro⟩, step381743⟩, step381744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310159 : Forces 13 101 13 [1,4,10,0,6,12,3,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step381745 : Forces 13 101 14 [1,4,10,0,6,0,3,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step381746 : Forces 13 101 14 [1,4,10,13,6,0,3,8,12,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step381747 : Forces 13 101 14 [1,4,10,0,6,13,3,8,12,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step381748 : Forces 13 101 14 [1,4,10,0,6,0,3,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step310160 : Forces 13 101 13 [1,4,10,0,6,0,3,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step381745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381746⟩, True.intro⟩, step381747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381749 : Forces 13 101 14 [1,4,10,0,6,0,3,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step381750 : Forces 13 101 14 [1,4,10,13,6,0,3,8,0,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step381751 : Forces 13 101 14 [1,4,10,0,6,13,3,8,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step381752 : Forces 13 101 14 [1,4,10,0,6,0,3,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step310161 : Forces 13 101 13 [1,4,10,0,6,0,3,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step381749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381750⟩, True.intro⟩, step381751⟩, True.intro⟩, True.intro⟩, step381752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217188 : Forces 13 101 12 [1,4,10,0,6,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step310157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310158⟩, True.intro⟩, step310159⟩, True.intro⟩, True.intro⟩, step310160⟩, step310161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139872 : Forces 13 101 11 [1,4,10,0,6,0,3,8,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step217188
  decide +kernel

theorem step310162 : Forces 13 101 13 [1,4,0,10,6,0,3,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310163 : Forces 13 101 13 [1,4,12,10,6,0,3,8,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step381753 : Forces 13 101 14 [1,4,0,10,6,12,3,8,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step381754 : Forces 13 101 14 [1,4,13,10,6,12,3,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step381755 : Forces 13 101 14 [1,4,0,10,6,12,3,8,13,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step420890 : Forces 13 101 15 [1,4,0,10,6,12,3,8,0,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420891 : Forces 13 101 15 [1,4,14,10,6,12,3,8,0,13,7,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step420892 : Forces 13 101 15 [1,4,0,10,6,12,3,8,14,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step381756 : Forces 13 101 14 [1,4,0,10,6,12,3,8,0,13,7,2] [] Required := by
  refine splitGap ?_ step420890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310164 : Forces 13 101 13 [1,4,0,10,6,12,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step381753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381755⟩, step381756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381757 : Forces 13 101 14 [1,4,0,10,6,0,3,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step381758 : Forces 13 101 14 [1,4,13,10,6,0,3,8,12,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step381759 : Forces 13 101 14 [1,4,0,10,6,13,3,8,12,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step381760 : Forces 13 101 14 [1,4,0,10,6,0,3,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step310165 : Forces 13 101 13 [1,4,0,10,6,0,3,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step381757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381758⟩, True.intro⟩, True.intro⟩, step381759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381761 : Forces 13 101 14 [1,4,0,10,6,0,3,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step420893 : Forces 13 101 15 [1,4,13,10,6,0,3,8,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step420894 : Forces 13 101 15 [1,4,13,10,6,14,3,8,0,12,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step420895 : Forces 13 101 15 [1,4,13,10,6,0,3,8,14,12,7,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step381762 : Forces 13 101 14 [1,4,13,10,6,0,3,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step420893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420894⟩, True.intro⟩, True.intro⟩, step420895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381763 : Forces 13 101 14 [1,4,0,10,6,13,3,8,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step381764 : Forces 13 101 14 [1,4,0,10,6,0,3,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step310166 : Forces 13 101 13 [1,4,0,10,6,0,3,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step381761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381762⟩, True.intro⟩, True.intro⟩, step381763⟩, True.intro⟩, True.intro⟩, step381764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217189 : Forces 13 101 12 [1,4,0,10,6,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step310162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310163⟩, True.intro⟩, True.intro⟩, step310164⟩, True.intro⟩, True.intro⟩, step310165⟩, step310166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139873 : Forces 13 101 11 [1,4,0,10,6,0,3,8,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step217189
  decide +kernel

theorem step139874 : Forces 13 101 11 [1,4,0,0,6,10,3,8,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938d24318818c2)] ?_
  decide +kernel

theorem step310167 : Forces 13 101 13 [1,4,0,0,6,0,3,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step381765 : Forces 13 101 14 [1,4,12,0,6,0,3,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step420896 : Forces 13 101 15 [1,4,12,13,6,0,3,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step420897 : Forces 13 101 15 [1,4,12,13,6,14,3,8,10,0,7,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step420898 : Forces 13 101 15 [1,4,12,13,6,0,3,8,10,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step381766 : Forces 13 101 14 [1,4,12,13,6,0,3,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step420896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381767 : Forces 13 101 14 [1,4,12,0,6,13,3,8,10,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step381768 : Forces 13 101 14 [1,4,12,0,6,0,3,8,10,13,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step310168 : Forces 13 101 13 [1,4,12,0,6,0,3,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step381765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381766⟩, True.intro⟩, step381767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310169 : Forces 13 101 13 [1,4,0,12,6,0,3,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step310170 : Forces 13 101 13 [1,4,0,0,6,12,3,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step310171 : Forces 13 101 13 [1,4,0,0,6,0,3,8,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217190 : Forces 13 101 12 [1,4,0,0,6,0,3,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step310167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310168⟩, step310169⟩, True.intro⟩, step310170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139875 : Forces 13 101 11 [1,4,0,0,6,0,3,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step217190
  decide +kernel

theorem step310172 : Forces 13 101 13 [1,4,0,0,6,0,3,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step310173 : Forces 13 101 13 [1,4,12,0,6,0,3,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step381769 : Forces 13 101 14 [1,4,0,12,6,0,3,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381770 : Forces 13 101 14 [1,4,13,12,6,0,3,8,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step381771 : Forces 13 101 14 [1,4,0,12,6,13,3,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step381772 : Forces 13 101 14 [1,4,0,12,6,0,3,8,13,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step310174 : Forces 13 101 13 [1,4,0,12,6,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step381769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381770⟩, True.intro⟩, True.intro⟩, step381771⟩, True.intro⟩, True.intro⟩, step381772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381773 : Forces 13 101 14 [1,4,0,0,6,12,3,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step381774 : Forces 13 101 14 [1,4,13,0,6,12,3,8,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step381775 : Forces 13 101 14 [1,4,0,13,6,12,3,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381776 : Forces 13 101 14 [1,4,0,0,6,12,3,8,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step310175 : Forces 13 101 13 [1,4,0,0,6,12,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step381773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381774⟩, step381775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381777 : Forces 13 101 14 [1,4,0,0,6,0,3,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step381778 : Forces 13 101 14 [1,4,13,0,6,0,3,8,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step381779 : Forces 13 101 14 [1,4,0,13,6,0,3,8,12,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381780 : Forces 13 101 14 [1,4,0,0,6,13,3,8,12,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step310176 : Forces 13 101 13 [1,4,0,0,6,0,3,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step381777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381778⟩, step381779⟩, True.intro⟩, step381780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217191 : Forces 13 101 12 [1,4,0,0,6,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step310172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310173⟩, step310174⟩, True.intro⟩, step310175⟩, True.intro⟩, True.intro⟩, step310176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139876 : Forces 13 101 11 [1,4,0,0,6,0,3,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step217191
  decide +kernel

theorem step79456 : Forces 13 101 10 [1,4,0,0,6,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step139871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139872⟩, step139873⟩, True.intro⟩, step139874⟩, True.intro⟩, True.intro⟩, step139875⟩, step139876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37772 : Forces 13 101 9 [1,4,0,0,6,0,3,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79456
  decide +kernel

theorem step139877 : Forces 13 101 11 [1,4,0,0,6,0,3,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217192 : Forces 13 101 12 [1,4,10,0,6,0,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step310177 : Forces 13 101 13 [1,4,10,11,6,0,3,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step310178 : Forces 13 101 13 [1,4,10,11,6,12,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step310179 : Forces 13 101 13 [1,4,10,11,6,0,3,12,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step310180 : Forces 13 101 13 [1,4,10,11,6,0,3,0,8,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step217193 : Forces 13 101 12 [1,4,10,11,6,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step310177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310178⟩, True.intro⟩, step310179⟩, True.intro⟩, step310180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217194 : Forces 13 101 12 [1,4,10,0,6,11,3,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step217195 : Forces 13 101 12 [1,4,10,0,6,0,3,11,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step310181 : Forces 13 101 13 [1,4,10,0,6,0,3,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step310182 : Forces 13 101 13 [1,4,10,12,6,0,3,0,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step310183 : Forces 13 101 13 [1,4,10,0,6,12,3,0,8,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step310184 : Forces 13 101 13 [1,4,10,0,6,0,3,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step217196 : Forces 13 101 12 [1,4,10,0,6,0,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step310181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310182⟩, True.intro⟩, step310183⟩, True.intro⟩, step310184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139878 : Forces 13 101 11 [1,4,10,0,6,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step217192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217193⟩, True.intro⟩, step217194⟩, True.intro⟩, step217195⟩, True.intro⟩, step217196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217197 : Forces 13 101 12 [1,4,0,10,6,0,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217198 : Forces 13 101 12 [1,4,11,10,6,0,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step310185 : Forces 13 101 13 [1,4,0,10,6,11,3,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310186 : Forces 13 101 13 [1,4,12,10,6,11,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step310187 : Forces 13 101 13 [1,4,0,10,6,11,3,12,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step310188 : Forces 13 101 13 [1,4,0,10,6,11,3,0,8,12,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step217199 : Forces 13 101 12 [1,4,0,10,6,11,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step310185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310187⟩, True.intro⟩, step310188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310189 : Forces 13 101 13 [1,4,0,10,6,0,3,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310190 : Forces 13 101 13 [1,4,12,10,6,0,3,11,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step310191 : Forces 13 101 13 [1,4,0,10,6,12,3,11,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step310192 : Forces 13 101 13 [1,4,0,10,6,0,3,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step217200 : Forces 13 101 12 [1,4,0,10,6,0,3,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step310189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310190⟩, True.intro⟩, True.intro⟩, step310191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310193 : Forces 13 101 13 [1,4,0,10,6,0,3,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310194 : Forces 13 101 13 [1,4,12,10,6,0,3,0,8,11,7,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step310195 : Forces 13 101 13 [1,4,0,10,6,12,3,0,8,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step310196 : Forces 13 101 13 [1,4,0,10,6,0,3,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step217201 : Forces 13 101 12 [1,4,0,10,6,0,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step310193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310194⟩, True.intro⟩, True.intro⟩, step310195⟩, True.intro⟩, step310196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139879 : Forces 13 101 11 [1,4,0,10,6,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step217197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217198⟩, True.intro⟩, True.intro⟩, step217199⟩, True.intro⟩, step217200⟩, True.intro⟩, step217201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217202 : Forces 13 101 12 [1,4,0,0,6,10,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step217203 : Forces 13 101 12 [1,4,11,0,6,10,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step310197 : Forces 13 101 13 [1,4,0,11,6,10,3,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310198 : Forces 13 101 13 [1,4,12,11,6,10,3,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step310199 : Forces 13 101 13 [1,4,0,11,6,10,3,12,8,0,7,2] [] Required := by
  refine priced 61 [(1,p 0x326292314818a38c518528a44718838c2),(2,p 0x326292314818a38c518528a3c718838c2),(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step310200 : Forces 13 101 13 [1,4,0,11,6,10,3,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step217204 : Forces 13 101 12 [1,4,0,11,6,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step310197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310199⟩, True.intro⟩, step310200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217205 : Forces 13 101 12 [1,4,0,0,6,10,3,11,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step217206 : Forces 13 101 12 [1,4,0,0,6,10,3,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step139880 : Forces 13 101 11 [1,4,0,0,6,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step217202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217203⟩, step217204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217205⟩, True.intro⟩, step217206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217207 : Forces 13 101 12 [1,4,0,0,6,0,3,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step310201 : Forces 13 101 13 [1,4,11,0,6,0,3,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step310202 : Forces 13 101 13 [1,4,11,12,6,0,3,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step310203 : Forces 13 101 13 [1,4,11,0,6,12,3,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step310204 : Forces 13 101 13 [1,4,11,0,6,0,3,10,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217208 : Forces 13 101 12 [1,4,11,0,6,0,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step310201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310202⟩, True.intro⟩, step310203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310205 : Forces 13 101 13 [1,4,0,11,6,0,3,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310206 : Forces 13 101 13 [1,4,12,11,6,0,3,10,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step310207 : Forces 13 101 13 [1,4,0,11,6,12,3,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step310208 : Forces 13 101 13 [1,4,0,11,6,0,3,10,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217209 : Forces 13 101 12 [1,4,0,11,6,0,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step310205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310206⟩, True.intro⟩, True.intro⟩, step310207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310209 : Forces 13 101 13 [1,4,0,0,6,11,3,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step310210 : Forces 13 101 13 [1,4,12,0,6,11,3,10,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step310211 : Forces 13 101 13 [1,4,0,12,6,11,3,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step310212 : Forces 13 101 13 [1,4,0,0,6,11,3,10,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step217210 : Forces 13 101 12 [1,4,0,0,6,11,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step310209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310210⟩, step310211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217211 : Forces 13 101 12 [1,4,0,0,6,0,3,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step139881 : Forces 13 101 11 [1,4,0,0,6,0,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step217207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217208⟩, step217209⟩, True.intro⟩, step217210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217212 : Forces 13 101 12 [1,4,0,0,6,0,3,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step310213 : Forces 13 101 13 [1,4,11,0,6,0,3,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step310214 : Forces 13 101 13 [1,4,11,12,6,0,3,0,8,10,7,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step310215 : Forces 13 101 13 [1,4,11,0,6,12,3,0,8,10,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step310216 : Forces 13 101 13 [1,4,11,0,6,0,3,12,8,10,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step217213 : Forces 13 101 12 [1,4,11,0,6,0,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step310213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310214⟩, True.intro⟩, step310215⟩, True.intro⟩, step310216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217214 : Forces 13 101 12 [1,4,0,11,6,0,3,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step217215 : Forces 13 101 12 [1,4,0,0,6,11,3,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step217216 : Forces 13 101 12 [1,4,0,0,6,0,3,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step139882 : Forces 13 101 11 [1,4,0,0,6,0,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step217212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217213⟩, step217214⟩, True.intro⟩, step217215⟩, True.intro⟩, step217216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79457 : Forces 13 101 10 [1,4,0,0,6,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step139877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139878⟩, step139879⟩, True.intro⟩, step139880⟩, True.intro⟩, step139881⟩, True.intro⟩, step139882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37773 : Forces 13 101 9 [1,4,0,0,6,0,3,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79457
  decide +kernel

end Pure13L101
