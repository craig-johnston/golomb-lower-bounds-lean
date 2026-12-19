import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step70246 : Forces 13 101 10 [1,3,0,0,7,0,5,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step127709 : Forces 13 101 11 [1,3,9,0,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step127710 : Forces 13 101 11 [1,3,9,10,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step127711 : Forces 13 101 11 [1,3,9,0,7,10,5,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step127712 : Forces 13 101 11 [1,3,9,0,7,0,5,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step201880 : Forces 13 101 12 [1,3,9,0,7,0,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step201881 : Forces 13 101 12 [1,3,9,11,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 5 [(1,p 0xc94a49325071e398a),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step415112 : Forces 13 101 15 [1,3,9,0,7,11,5,0,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step415113 : Forces 13 101 15 [1,3,9,14,7,11,5,0,10,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step436808 : Forces 13 101 16 [1,3,9,0,7,11,5,14,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436809 : Forces 13 101 16 [1,3,9,15,7,11,5,14,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step436810 : Forces 13 101 16 [1,3,9,0,7,11,5,14,10,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step415114 : Forces 13 101 15 [1,3,9,0,7,11,5,14,10,0,6,2] [] Required := by
  refine splitGap ?_ step436808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436811 : Forces 13 101 16 [1,3,9,0,7,11,5,0,10,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436812 : Forces 13 101 16 [1,3,9,15,7,11,5,0,10,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step436813 : Forces 13 101 16 [1,3,9,0,7,11,5,15,10,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step415115 : Forces 13 101 15 [1,3,9,0,7,11,5,0,10,14,6,2] [] Required := by
  refine splitGap ?_ step436811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371027 : Forces 13 101 14 [1,3,9,0,7,11,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step415112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415114⟩, True.intro⟩, step415115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292407 : Forces 13 101 13 [1,3,9,0,7,11,5,0,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step371027
  decide +kernel

theorem step201882 : Forces 13 101 12 [1,3,9,0,7,11,5,0,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step292407
  decide +kernel

theorem step415116 : Forces 13 101 15 [1,3,9,0,7,0,5,11,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step415117 : Forces 13 101 15 [1,3,9,14,7,0,5,11,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step415118 : Forces 13 101 15 [1,3,9,0,7,14,5,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step436814 : Forces 13 101 16 [1,3,9,0,7,0,5,11,10,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436815 : Forces 13 101 16 [1,3,9,15,7,0,5,11,10,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step436816 : Forces 13 101 16 [1,3,9,0,7,15,5,11,10,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step415119 : Forces 13 101 15 [1,3,9,0,7,0,5,11,10,14,6,2] [] Required := by
  refine splitGap ?_ step436814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436815⟩, True.intro⟩, step436816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371028 : Forces 13 101 14 [1,3,9,0,7,0,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step415116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415117⟩, True.intro⟩, step415118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292408 : Forces 13 101 13 [1,3,9,0,7,0,5,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step371028
  decide +kernel

theorem step201883 : Forces 13 101 12 [1,3,9,0,7,0,5,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step292408
  decide +kernel

theorem step415120 : Forces 13 101 15 [1,3,9,0,7,0,5,0,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step415121 : Forces 13 101 15 [1,3,9,14,7,0,5,0,10,11,6,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step415122 : Forces 13 101 15 [1,3,9,0,7,14,5,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step415123 : Forces 13 101 15 [1,3,9,0,7,0,5,14,10,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step371029 : Forces 13 101 14 [1,3,9,0,7,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step415120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415121⟩, True.intro⟩, step415122⟩, True.intro⟩, step415123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292409 : Forces 13 101 13 [1,3,9,0,7,0,5,0,10,11,6,2] [] Required := by
  refine advance 0 3 ?_ step371029
  decide +kernel

theorem step201884 : Forces 13 101 12 [1,3,9,0,7,0,5,0,10,11,6,2] [] Required := by
  refine advance 1 3 ?_ step292409
  decide +kernel

theorem step127713 : Forces 13 101 11 [1,3,9,0,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step201880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201881⟩, True.intro⟩, step201882⟩, True.intro⟩, step201883⟩, True.intro⟩, step201884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201885 : Forces 13 101 12 [1,3,9,0,7,0,5,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step201886 : Forces 13 101 12 [1,3,9,11,7,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step201887 : Forces 13 101 12 [1,3,9,0,7,11,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step201888 : Forces 13 101 12 [1,3,9,0,7,0,5,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step415124 : Forces 13 101 15 [1,3,9,0,7,0,5,0,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step415125 : Forces 13 101 15 [1,3,9,14,7,0,5,0,11,10,6,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step415126 : Forces 13 101 15 [1,3,9,0,7,14,5,0,11,10,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step436817 : Forces 13 101 16 [1,3,9,0,7,0,5,14,11,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436818 : Forces 13 101 16 [1,3,9,15,7,0,5,14,11,10,6,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step436819 : Forces 13 101 16 [1,3,9,0,7,15,5,14,11,10,6,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step415127 : Forces 13 101 15 [1,3,9,0,7,0,5,14,11,10,6,2] [] Required := by
  refine splitGap ?_ step436817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436818⟩, True.intro⟩, step436819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371030 : Forces 13 101 14 [1,3,9,0,7,0,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step415124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415125⟩, True.intro⟩, step415126⟩, True.intro⟩, step415127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292410 : Forces 13 101 13 [1,3,9,0,7,0,5,0,11,10,6,2] [] Required := by
  refine advance 0 3 ?_ step371030
  decide +kernel

theorem step201889 : Forces 13 101 12 [1,3,9,0,7,0,5,0,11,10,6,2] [] Required := by
  refine advance 1 3 ?_ step292410
  decide +kernel

theorem step127714 : Forces 13 101 11 [1,3,9,0,7,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step201885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201886⟩, True.intro⟩, step201887⟩, True.intro⟩, step201888⟩, step201889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70247 : Forces 13 101 10 [1,3,9,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step127709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127710⟩, True.intro⟩, step127711⟩, True.intro⟩, step127712⟩, step127713⟩, step127714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127715 : Forces 13 101 11 [1,3,0,9,7,0,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127716 : Forces 13 101 11 [1,3,10,9,7,0,5,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step201890 : Forces 13 101 12 [1,3,0,9,7,10,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step201891 : Forces 13 101 12 [1,3,11,9,7,10,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step201892 : Forces 13 101 12 [1,3,0,9,7,10,5,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step292411 : Forces 13 101 13 [1,3,0,9,7,10,5,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292412 : Forces 13 101 13 [1,3,12,9,7,10,5,0,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step292413 : Forces 13 101 13 [1,3,0,9,7,10,5,12,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step292414 : Forces 13 101 13 [1,3,0,9,7,10,5,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step201893 : Forces 13 101 12 [1,3,0,9,7,10,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step292411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292413⟩, True.intro⟩, step292414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201894 : Forces 13 101 12 [1,3,0,9,7,10,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127717 : Forces 13 101 11 [1,3,0,9,7,10,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step201890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201892⟩, step201893⟩, step201894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201895 : Forces 13 101 12 [1,3,0,9,7,0,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201896 : Forces 13 101 12 [1,3,11,9,7,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step201897 : Forces 13 101 12 [1,3,0,9,7,11,5,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step292415 : Forces 13 101 13 [1,3,0,9,7,0,5,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292416 : Forces 13 101 13 [1,3,12,9,7,0,5,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step371031 : Forces 13 101 14 [1,3,0,9,7,12,5,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371032 : Forces 13 101 14 [1,3,13,9,7,12,5,10,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step371033 : Forces 13 101 14 [1,3,0,9,7,12,5,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step292417 : Forces 13 101 13 [1,3,0,9,7,12,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step371031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371034 : Forces 13 101 14 [1,3,0,9,7,0,5,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step371035 : Forces 13 101 14 [1,3,13,9,7,0,5,10,11,12,6,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step371036 : Forces 13 101 14 [1,3,0,9,7,13,5,10,11,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step292418 : Forces 13 101 13 [1,3,0,9,7,0,5,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step371034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371035⟩, True.intro⟩, True.intro⟩, step371036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201898 : Forces 13 101 12 [1,3,0,9,7,0,5,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step292415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292416⟩, True.intro⟩, True.intro⟩, step292417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292419 : Forces 13 101 13 [1,3,0,9,7,0,5,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292420 : Forces 13 101 13 [1,3,12,9,7,0,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292421 : Forces 13 101 13 [1,3,0,9,7,12,5,10,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step371037 : Forces 13 101 14 [1,3,0,9,7,0,5,10,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step371038 : Forces 13 101 14 [1,3,13,9,7,0,5,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371039 : Forces 13 101 14 [1,3,0,9,7,13,5,10,12,11,6,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step292422 : Forces 13 101 13 [1,3,0,9,7,0,5,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step371037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371038⟩, True.intro⟩, True.intro⟩, step371039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201899 : Forces 13 101 12 [1,3,0,9,7,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step292419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292420⟩, True.intro⟩, True.intro⟩, step292421⟩, True.intro⟩, True.intro⟩, step292422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127718 : Forces 13 101 11 [1,3,0,9,7,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step201895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201896⟩, True.intro⟩, True.intro⟩, step201897⟩, True.intro⟩, True.intro⟩, step201898⟩, step201899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201900 : Forces 13 101 12 [1,3,0,9,7,0,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201901 : Forces 13 101 12 [1,3,11,9,7,0,5,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step201902 : Forces 13 101 12 [1,3,0,9,7,11,5,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step201903 : Forces 13 101 12 [1,3,0,9,7,0,5,11,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step292423 : Forces 13 101 13 [1,3,0,9,7,0,5,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292424 : Forces 13 101 13 [1,3,12,9,7,0,5,0,10,11,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step292425 : Forces 13 101 13 [1,3,0,9,7,12,5,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step292426 : Forces 13 101 13 [1,3,0,9,7,0,5,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201904 : Forces 13 101 12 [1,3,0,9,7,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step292423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292424⟩, True.intro⟩, True.intro⟩, step292425⟩, True.intro⟩, step292426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127719 : Forces 13 101 11 [1,3,0,9,7,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step201900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201901⟩, True.intro⟩, True.intro⟩, step201902⟩, True.intro⟩, step201903⟩, True.intro⟩, step201904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127720 : Forces 13 101 11 [1,3,0,9,7,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70248 : Forces 13 101 10 [1,3,0,9,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step127715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127716⟩, True.intro⟩, True.intro⟩, step127717⟩, True.intro⟩, step127718⟩, step127719⟩, step127720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127721 : Forces 13 101 11 [1,3,0,0,7,9,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step127722 : Forces 13 101 11 [1,3,10,0,7,9,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step201905 : Forces 13 101 12 [1,3,0,10,7,9,5,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step201906 : Forces 13 101 12 [1,3,11,10,7,9,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step201907 : Forces 13 101 12 [1,3,0,10,7,9,5,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step292427 : Forces 13 101 13 [1,3,0,10,7,9,5,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292428 : Forces 13 101 13 [1,3,12,10,7,9,5,0,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step292429 : Forces 13 101 13 [1,3,0,10,7,9,5,12,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step292430 : Forces 13 101 13 [1,3,0,10,7,9,5,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step201908 : Forces 13 101 12 [1,3,0,10,7,9,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step292427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292429⟩, True.intro⟩, step292430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201909 : Forces 13 101 12 [1,3,0,10,7,9,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step127723 : Forces 13 101 11 [1,3,0,10,7,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step201905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201907⟩, step201908⟩, step201909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201910 : Forces 13 101 12 [1,3,0,0,7,9,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step201911 : Forces 13 101 12 [1,3,11,0,7,9,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292431 : Forces 13 101 13 [1,3,0,11,7,9,5,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292432 : Forces 13 101 13 [1,3,12,11,7,9,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292433 : Forces 13 101 13 [1,3,0,11,7,9,5,10,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step292434 : Forces 13 101 13 [1,3,0,11,7,9,5,10,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201912 : Forces 13 101 12 [1,3,0,11,7,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step292431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292433⟩, step292434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201913 : Forces 13 101 12 [1,3,0,0,7,9,5,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step292435 : Forces 13 101 13 [1,3,0,0,7,9,5,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step292436 : Forces 13 101 13 [1,3,12,0,7,9,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292437 : Forces 13 101 13 [1,3,0,12,7,9,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step292438 : Forces 13 101 13 [1,3,0,0,7,9,5,10,12,11,6,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step201914 : Forces 13 101 12 [1,3,0,0,7,9,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step292435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292436⟩, step292437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127724 : Forces 13 101 11 [1,3,0,0,7,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step201910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201911⟩, step201912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201913⟩, step201914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201915 : Forces 13 101 12 [1,3,0,0,7,9,5,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step201916 : Forces 13 101 12 [1,3,11,0,7,9,5,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step292439 : Forces 13 101 13 [1,3,0,11,7,9,5,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292440 : Forces 13 101 13 [1,3,12,11,7,9,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step292441 : Forces 13 101 13 [1,3,0,11,7,9,5,12,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step292442 : Forces 13 101 13 [1,3,0,11,7,9,5,0,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201917 : Forces 13 101 12 [1,3,0,11,7,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step292439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292441⟩, True.intro⟩, step292442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201918 : Forces 13 101 12 [1,3,0,0,7,9,5,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step201919 : Forces 13 101 12 [1,3,0,0,7,9,5,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step127725 : Forces 13 101 11 [1,3,0,0,7,9,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step201915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201916⟩, step201917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201918⟩, True.intro⟩, step201919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127726 : Forces 13 101 11 [1,3,0,0,7,9,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step70249 : Forces 13 101 10 [1,3,0,0,7,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step127721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127722⟩, step127723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127724⟩, step127725⟩, step127726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127727 : Forces 13 101 11 [1,3,0,0,7,0,5,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step127728 : Forces 13 101 11 [1,3,10,0,7,0,5,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step201920 : Forces 13 101 12 [1,3,0,10,7,0,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201921 : Forces 13 101 12 [1,3,11,10,7,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step292443 : Forces 13 101 13 [1,3,0,10,7,11,5,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292444 : Forces 13 101 13 [1,3,12,10,7,11,5,9,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step371040 : Forces 13 101 14 [1,3,0,10,7,11,5,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371041 : Forces 13 101 14 [1,3,13,10,7,11,5,9,12,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step371042 : Forces 13 101 14 [1,3,0,10,7,11,5,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step292445 : Forces 13 101 13 [1,3,0,10,7,11,5,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step371040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292446 : Forces 13 101 13 [1,3,0,10,7,11,5,9,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step201922 : Forces 13 101 12 [1,3,0,10,7,11,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step292443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292445⟩, step292446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292447 : Forces 13 101 13 [1,3,0,10,7,0,5,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292448 : Forces 13 101 13 [1,3,12,10,7,0,5,9,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step292449 : Forces 13 101 13 [1,3,0,10,7,12,5,9,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step292450 : Forces 13 101 13 [1,3,0,10,7,0,5,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201923 : Forces 13 101 12 [1,3,0,10,7,0,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step292447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292448⟩, True.intro⟩, True.intro⟩, step292449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201924 : Forces 13 101 12 [1,3,0,10,7,0,5,9,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step127729 : Forces 13 101 11 [1,3,0,10,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step201920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201921⟩, True.intro⟩, True.intro⟩, step201922⟩, True.intro⟩, True.intro⟩, step201923⟩, step201924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201925 : Forces 13 101 12 [1,3,0,0,7,10,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step201926 : Forces 13 101 12 [1,3,11,0,7,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step292451 : Forces 13 101 13 [1,3,0,11,7,10,5,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step292452 : Forces 13 101 13 [1,3,12,11,7,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step371043 : Forces 13 101 14 [1,3,0,11,7,10,5,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371044 : Forces 13 101 14 [1,3,13,11,7,10,5,9,12,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step371045 : Forces 13 101 14 [1,3,0,11,7,10,5,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step292453 : Forces 13 101 13 [1,3,0,11,7,10,5,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step371043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292454 : Forces 13 101 13 [1,3,0,11,7,10,5,9,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201927 : Forces 13 101 12 [1,3,0,11,7,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step292451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292453⟩, step292454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292455 : Forces 13 101 13 [1,3,0,0,7,10,5,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292456 : Forces 13 101 13 [1,3,12,0,7,10,5,9,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step371046 : Forces 13 101 14 [1,3,0,12,7,10,5,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371047 : Forces 13 101 14 [1,3,13,12,7,10,5,9,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step371048 : Forces 13 101 14 [1,3,0,12,7,10,5,9,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292457 : Forces 13 101 13 [1,3,0,12,7,10,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step371046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292458 : Forces 13 101 13 [1,3,0,0,7,10,5,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201928 : Forces 13 101 12 [1,3,0,0,7,10,5,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step292455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292456⟩, step292457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201929 : Forces 13 101 12 [1,3,0,0,7,10,5,9,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127730 : Forces 13 101 11 [1,3,0,0,7,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step201925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201926⟩, step201927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201928⟩, step201929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201930 : Forces 13 101 12 [1,3,0,0,7,0,5,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step201931 : Forces 13 101 12 [1,3,11,0,7,0,5,9,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step292459 : Forces 13 101 13 [1,3,0,11,7,0,5,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371049 : Forces 13 101 14 [1,3,12,11,7,0,5,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step371050 : Forces 13 101 14 [1,3,12,11,7,13,5,9,10,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step371051 : Forces 13 101 14 [1,3,12,11,7,0,5,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step292460 : Forces 13 101 13 [1,3,12,11,7,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step371049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292461 : Forces 13 101 13 [1,3,0,11,7,12,5,9,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step292462 : Forces 13 101 13 [1,3,0,11,7,0,5,9,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201932 : Forces 13 101 12 [1,3,0,11,7,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step292459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292460⟩, True.intro⟩, True.intro⟩, step292461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292463 : Forces 13 101 13 [1,3,0,0,7,11,5,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292464 : Forces 13 101 13 [1,3,12,0,7,11,5,9,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step292465 : Forces 13 101 13 [1,3,0,12,7,11,5,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step292466 : Forces 13 101 13 [1,3,0,0,7,11,5,9,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step201933 : Forces 13 101 12 [1,3,0,0,7,11,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step292463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292464⟩, step292465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201934 : Forces 13 101 12 [1,3,0,0,7,0,5,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step127731 : Forces 13 101 11 [1,3,0,0,7,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step201930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201931⟩, step201932⟩, True.intro⟩, step201933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201935 : Forces 13 101 12 [1,3,0,0,7,0,5,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step201936 : Forces 13 101 12 [1,3,11,0,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step201937 : Forces 13 101 12 [1,3,0,11,7,0,5,9,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step201938 : Forces 13 101 12 [1,3,0,0,7,11,5,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step292467 : Forces 13 101 13 [1,3,0,0,7,0,5,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step292468 : Forces 13 101 13 [1,3,12,0,7,0,5,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step371052 : Forces 13 101 14 [1,3,0,12,7,0,5,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step371053 : Forces 13 101 14 [1,3,13,12,7,0,5,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step371054 : Forces 13 101 14 [1,3,0,12,7,13,5,9,11,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step292469 : Forces 13 101 13 [1,3,0,12,7,0,5,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step371052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371053⟩, True.intro⟩, True.intro⟩, step371054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371055 : Forces 13 101 14 [1,3,0,0,7,12,5,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step371056 : Forces 13 101 14 [1,3,13,0,7,12,5,9,11,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step371057 : Forces 13 101 14 [1,3,0,13,7,12,5,9,11,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step292470 : Forces 13 101 13 [1,3,0,0,7,12,5,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step371055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371056⟩, step371057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201939 : Forces 13 101 12 [1,3,0,0,7,0,5,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step292467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292468⟩, step292469⟩, True.intro⟩, step292470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127732 : Forces 13 101 11 [1,3,0,0,7,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step201935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201936⟩, step201937⟩, True.intro⟩, step201938⟩, True.intro⟩, True.intro⟩, step201939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70250 : Forces 13 101 10 [1,3,0,0,7,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step127727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127728⟩, step127729⟩, True.intro⟩, step127730⟩, True.intro⟩, True.intro⟩, step127731⟩, step127732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127733 : Forces 13 101 11 [1,3,0,0,7,0,5,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201940 : Forces 13 101 12 [1,3,10,0,7,0,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step292471 : Forces 13 101 13 [1,3,10,11,7,0,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step292472 : Forces 13 101 13 [1,3,10,11,7,12,5,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step292473 : Forces 13 101 13 [1,3,10,11,7,0,5,12,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step292474 : Forces 13 101 13 [1,3,10,11,7,0,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201941 : Forces 13 101 12 [1,3,10,11,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step292471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292472⟩, True.intro⟩, step292473⟩, True.intro⟩, step292474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292475 : Forces 13 101 13 [1,3,10,0,7,11,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step292476 : Forces 13 101 13 [1,3,10,12,7,11,5,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step436820 : Forces 13 101 16 [1,3,10,0,7,11,5,12,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436821 : Forces 13 101 16 [1,3,10,15,7,11,5,12,9,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step436822 : Forces 13 101 16 [1,3,10,0,7,11,5,12,9,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step415128 : Forces 13 101 15 [1,3,10,0,7,11,5,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step436820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371058 : Forces 13 101 14 [1,3,10,0,7,11,5,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step415128
  decide +kernel

theorem step292477 : Forces 13 101 13 [1,3,10,0,7,11,5,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step371058
  decide +kernel

theorem step292478 : Forces 13 101 13 [1,3,10,0,7,11,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step201942 : Forces 13 101 12 [1,3,10,0,7,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step292475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292477⟩, True.intro⟩, step292478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292479 : Forces 13 101 13 [1,3,10,0,7,0,5,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step292480 : Forces 13 101 13 [1,3,10,12,7,0,5,11,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step436823 : Forces 13 101 16 [1,3,10,0,7,12,5,11,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436824 : Forces 13 101 16 [1,3,10,15,7,12,5,11,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step436825 : Forces 13 101 16 [1,3,10,0,7,12,5,11,9,15,6,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step415129 : Forces 13 101 15 [1,3,10,0,7,12,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step436823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371059 : Forces 13 101 14 [1,3,10,0,7,12,5,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step415129
  decide +kernel

theorem step292481 : Forces 13 101 13 [1,3,10,0,7,12,5,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step371059
  decide +kernel

theorem step292482 : Forces 13 101 13 [1,3,10,0,7,0,5,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201943 : Forces 13 101 12 [1,3,10,0,7,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step292479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292480⟩, True.intro⟩, step292481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292483 : Forces 13 101 13 [1,3,10,0,7,0,5,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step292484 : Forces 13 101 13 [1,3,10,12,7,0,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step292485 : Forces 13 101 13 [1,3,10,0,7,12,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step292486 : Forces 13 101 13 [1,3,10,0,7,0,5,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201944 : Forces 13 101 12 [1,3,10,0,7,0,5,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step292483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292484⟩, True.intro⟩, step292485⟩, True.intro⟩, step292486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127734 : Forces 13 101 11 [1,3,10,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step201940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201941⟩, True.intro⟩, step201942⟩, True.intro⟩, step201943⟩, True.intro⟩, step201944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201945 : Forces 13 101 12 [1,3,0,10,7,0,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292487 : Forces 13 101 13 [1,3,11,10,7,0,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step292488 : Forces 13 101 13 [1,3,11,10,7,12,5,0,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step292489 : Forces 13 101 13 [1,3,11,10,7,0,5,12,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step292490 : Forces 13 101 13 [1,3,11,10,7,0,5,0,9,12,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step201946 : Forces 13 101 12 [1,3,11,10,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step292487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292488⟩, True.intro⟩, step292489⟩, True.intro⟩, step292490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292491 : Forces 13 101 13 [1,3,0,10,7,11,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292492 : Forces 13 101 13 [1,3,12,10,7,11,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step292493 : Forces 13 101 13 [1,3,0,10,7,11,5,12,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step292494 : Forces 13 101 13 [1,3,0,10,7,11,5,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step201947 : Forces 13 101 12 [1,3,0,10,7,11,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step292491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292493⟩, True.intro⟩, step292494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292495 : Forces 13 101 13 [1,3,0,10,7,0,5,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292496 : Forces 13 101 13 [1,3,12,10,7,0,5,11,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step292497 : Forces 13 101 13 [1,3,0,10,7,12,5,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step292498 : Forces 13 101 13 [1,3,0,10,7,0,5,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201948 : Forces 13 101 12 [1,3,0,10,7,0,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step292495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292496⟩, True.intro⟩, True.intro⟩, step292497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201949 : Forces 13 101 12 [1,3,0,10,7,0,5,0,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step127735 : Forces 13 101 11 [1,3,0,10,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step201945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201946⟩, True.intro⟩, True.intro⟩, step201947⟩, True.intro⟩, step201948⟩, True.intro⟩, step201949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201950 : Forces 13 101 12 [1,3,0,0,7,10,5,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step201951 : Forces 13 101 12 [1,3,11,0,7,10,5,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step292499 : Forces 13 101 13 [1,3,0,11,7,10,5,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292500 : Forces 13 101 13 [1,3,12,11,7,10,5,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step292501 : Forces 13 101 13 [1,3,0,11,7,10,5,12,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step292502 : Forces 13 101 13 [1,3,0,11,7,10,5,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201952 : Forces 13 101 12 [1,3,0,11,7,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step292499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292501⟩, True.intro⟩, step292502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292503 : Forces 13 101 13 [1,3,0,0,7,10,5,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292504 : Forces 13 101 13 [1,3,12,0,7,10,5,11,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371060 : Forces 13 101 14 [1,3,0,12,7,10,5,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371061 : Forces 13 101 14 [1,3,13,12,7,10,5,11,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step371062 : Forces 13 101 14 [1,3,0,12,7,10,5,11,9,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292505 : Forces 13 101 13 [1,3,0,12,7,10,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step371060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292506 : Forces 13 101 13 [1,3,0,0,7,10,5,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201953 : Forces 13 101 12 [1,3,0,0,7,10,5,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step292503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292504⟩, step292505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201954 : Forces 13 101 12 [1,3,0,0,7,10,5,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127736 : Forces 13 101 11 [1,3,0,0,7,10,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step201950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201951⟩, step201952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201953⟩, True.intro⟩, step201954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201955 : Forces 13 101 12 [1,3,0,0,7,0,5,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step201956 : Forces 13 101 12 [1,3,11,0,7,0,5,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292507 : Forces 13 101 13 [1,3,0,11,7,0,5,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292508 : Forces 13 101 13 [1,3,12,11,7,0,5,10,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292509 : Forces 13 101 13 [1,3,0,11,7,12,5,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step292510 : Forces 13 101 13 [1,3,0,11,7,0,5,10,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step201957 : Forces 13 101 12 [1,3,0,11,7,0,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step292507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292508⟩, True.intro⟩, True.intro⟩, step292509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292511 : Forces 13 101 13 [1,3,0,0,7,11,5,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292512 : Forces 13 101 13 [1,3,12,0,7,11,5,10,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292513 : Forces 13 101 13 [1,3,0,12,7,11,5,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step292514 : Forces 13 101 13 [1,3,0,0,7,11,5,10,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step201958 : Forces 13 101 12 [1,3,0,0,7,11,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step292511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292512⟩, step292513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201959 : Forces 13 101 12 [1,3,0,0,7,0,5,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step127737 : Forces 13 101 11 [1,3,0,0,7,0,5,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step201955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201956⟩, step201957⟩, True.intro⟩, step201958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201960 : Forces 13 101 12 [1,3,0,0,7,0,5,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step292515 : Forces 13 101 13 [1,3,11,0,7,0,5,0,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step292516 : Forces 13 101 13 [1,3,11,12,7,0,5,0,9,10,6,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step292517 : Forces 13 101 13 [1,3,11,0,7,12,5,0,9,10,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step371063 : Forces 13 101 14 [1,3,11,0,7,0,5,12,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step371064 : Forces 13 101 14 [1,3,11,13,7,0,5,12,9,10,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step371065 : Forces 13 101 14 [1,3,11,0,7,13,5,12,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step292518 : Forces 13 101 13 [1,3,11,0,7,0,5,12,9,10,6,2] [] Required := by
  refine splitGap ?_ step371063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371064⟩, True.intro⟩, step371065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201961 : Forces 13 101 12 [1,3,11,0,7,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step292515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292516⟩, True.intro⟩, step292517⟩, True.intro⟩, step292518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201962 : Forces 13 101 12 [1,3,0,11,7,0,5,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step201963 : Forces 13 101 12 [1,3,0,0,7,11,5,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step201964 : Forces 13 101 12 [1,3,0,0,7,0,5,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step127738 : Forces 13 101 11 [1,3,0,0,7,0,5,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step201960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201961⟩, step201962⟩, True.intro⟩, step201963⟩, True.intro⟩, step201964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70251 : Forces 13 101 10 [1,3,0,0,7,0,5,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step127733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127734⟩, step127735⟩, True.intro⟩, step127736⟩, True.intro⟩, step127737⟩, True.intro⟩, step127738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127739 : Forces 13 101 11 [1,3,0,0,7,0,5,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201965 : Forces 13 101 12 [1,3,10,0,7,0,5,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step201966 : Forces 13 101 12 [1,3,10,11,7,0,5,0,0,9,6,2] [] Required := by
  refine priced 10002 [(556,p 0x655250722398a),(1111,p 0x55321071e398a),(2777,p 0x4c8420318c)] ?_
  decide +kernel

theorem step201967 : Forces 13 101 12 [1,3,10,0,7,11,5,0,0,9,6,2] [] Required := by
  refine priced 20 [(1,p 0x655290712830841478c41862083102),(7,p 0x4c84202108),(4,p 0x264210)] ?_
  decide +kernel

theorem step201968 : Forces 13 101 12 [1,3,10,0,7,0,5,11,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step292519 : Forces 13 101 13 [1,3,10,0,7,0,5,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step292520 : Forces 13 101 13 [1,3,10,12,7,0,5,0,11,9,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step292521 : Forces 13 101 13 [1,3,10,0,7,12,5,0,11,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step292522 : Forces 13 101 13 [1,3,10,0,7,0,5,12,11,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201969 : Forces 13 101 12 [1,3,10,0,7,0,5,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step292519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292520⟩, True.intro⟩, step292521⟩, True.intro⟩, step292522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127740 : Forces 13 101 11 [1,3,10,0,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step201965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201966⟩, True.intro⟩, step201967⟩, True.intro⟩, step201968⟩, step201969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127741 : Forces 13 101 11 [1,3,0,10,7,0,5,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step127742 : Forces 13 101 11 [1,3,0,0,7,10,5,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step127743 : Forces 13 101 11 [1,3,0,0,7,0,5,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step201970 : Forces 13 101 12 [1,3,0,0,7,0,5,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201971 : Forces 13 101 12 [1,3,11,0,7,0,5,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step292523 : Forces 13 101 13 [1,3,0,11,7,0,5,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292524 : Forces 13 101 13 [1,3,12,11,7,0,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292525 : Forces 13 101 13 [1,3,0,11,7,12,5,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step292526 : Forces 13 101 13 [1,3,0,11,7,0,5,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201972 : Forces 13 101 12 [1,3,0,11,7,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step292523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292524⟩, True.intro⟩, True.intro⟩, step292525⟩, True.intro⟩, step292526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292527 : Forces 13 101 13 [1,3,0,0,7,11,5,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step292528 : Forces 13 101 13 [1,3,12,0,7,11,5,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292529 : Forces 13 101 13 [1,3,0,12,7,11,5,0,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step292530 : Forces 13 101 13 [1,3,0,0,7,11,5,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201973 : Forces 13 101 12 [1,3,0,0,7,11,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step292527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292528⟩, step292529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292531 : Forces 13 101 13 [1,3,0,0,7,0,5,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step292532 : Forces 13 101 13 [1,3,12,0,7,0,5,11,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292533 : Forces 13 101 13 [1,3,0,12,7,0,5,11,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step292534 : Forces 13 101 13 [1,3,0,0,7,12,5,11,10,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step201974 : Forces 13 101 12 [1,3,0,0,7,0,5,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step292531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292532⟩, step292533⟩, True.intro⟩, step292534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127744 : Forces 13 101 11 [1,3,0,0,7,0,5,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step201970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201971⟩, step201972⟩, True.intro⟩, step201973⟩, True.intro⟩, step201974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70252 : Forces 13 101 10 [1,3,0,0,7,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step127739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127740⟩, step127741⟩, True.intro⟩, step127742⟩, True.intro⟩, step127743⟩, step127744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32771 : Forces 13 101 9 [1,3,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step70246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70247⟩, step70248⟩, True.intro⟩, step70249⟩, True.intro⟩, step70250⟩, step70251⟩, step70252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14566 : Forces 13 101 8 [1,3,0,0,7,0,5,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step32771
  decide +kernel

end Pure13L101
