import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42391 : Forces 13 101 9 [1,0,7,0,4,0,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step149808 : Forces 13 101 11 [1,8,7,0,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step149809 : Forces 13 101 11 [1,8,7,10,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step149810 : Forces 13 101 11 [1,8,7,0,4,10,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step149811 : Forces 13 101 11 [1,8,7,0,4,0,6,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step228612 : Forces 13 101 12 [1,8,7,0,4,0,6,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228613 : Forces 13 101 12 [1,8,7,11,4,0,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step228614 : Forces 13 101 12 [1,8,7,0,4,11,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step322167 : Forces 13 101 13 [1,8,7,0,4,0,6,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322168 : Forces 13 101 13 [1,8,7,12,4,0,6,11,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step322169 : Forces 13 101 13 [1,8,7,0,4,12,6,11,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step322170 : Forces 13 101 13 [1,8,7,0,4,0,6,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228615 : Forces 13 101 12 [1,8,7,0,4,0,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step322167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322168⟩, True.intro⟩, step322169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228616 : Forces 13 101 12 [1,8,7,0,4,0,6,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149812 : Forces 13 101 11 [1,8,7,0,4,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step228612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228613⟩, True.intro⟩, step228614⟩, True.intro⟩, step228615⟩, True.intro⟩, step228616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149813 : Forces 13 101 11 [1,8,7,0,4,0,6,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step87742 : Forces 13 101 10 [1,8,7,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149809⟩, True.intro⟩, step149810⟩, True.intro⟩, step149811⟩, step149812⟩, step149813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42392 : Forces 13 101 9 [1,8,7,0,4,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87742
  decide +kernel

theorem step42393 : Forces 13 101 9 [1,0,7,8,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step87743 : Forces 13 101 10 [1,0,7,0,4,8,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step228617 : Forces 13 101 12 [1,9,7,0,4,8,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step228618 : Forces 13 101 12 [1,9,7,11,4,8,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step228619 : Forces 13 101 12 [1,9,7,0,4,8,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step389821 : Forces 13 101 14 [1,9,7,0,4,8,6,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389822 : Forces 13 101 14 [1,9,7,13,4,8,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step442048 : Forces 13 101 16 [1,9,7,0,4,8,6,13,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442049 : Forces 13 101 16 [1,9,7,15,4,8,6,13,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step442050 : Forces 13 101 16 [1,9,7,0,4,8,6,13,11,15,3,2] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step425801 : Forces 13 101 15 [1,9,7,0,4,8,6,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step442048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389823 : Forces 13 101 14 [1,9,7,0,4,8,6,13,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step425801
  decide +kernel

theorem step389824 : Forces 13 101 14 [1,9,7,0,4,8,6,0,11,13,3,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step322171 : Forces 13 101 13 [1,9,7,0,4,8,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step389821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389823⟩, True.intro⟩, step389824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228620 : Forces 13 101 12 [1,9,7,0,4,8,6,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322171
  decide +kernel

theorem step228621 : Forces 13 101 12 [1,9,7,0,4,8,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149814 : Forces 13 101 11 [1,9,7,0,4,8,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228619⟩, step228620⟩, step228621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87744 : Forces 13 101 10 [1,9,7,0,4,8,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149814
  decide +kernel

theorem step87745 : Forces 13 101 10 [1,0,7,9,4,8,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step87746 : Forces 13 101 10 [1,0,7,0,4,8,6,9,0,0,3,2] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e312618929320831e3882),(278,p 0x1964c4a0624e25261292911c831a3082),(416,p 0x653252812938b10830e1882),(973,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149815 : Forces 13 101 11 [1,0,7,0,4,8,6,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step149816 : Forces 13 101 11 [1,10,7,0,4,8,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step149817 : Forces 13 101 11 [1,0,7,10,4,8,6,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step149818 : Forces 13 101 11 [1,0,7,0,4,8,6,10,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520628e314618a29320831e3882),(416,p 0xc98a48d14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step149819 : Forces 13 101 11 [1,0,7,0,4,8,6,0,9,10,3,2] [] Required := by
  refine priced 16 [(3,p 0x13210710830b14830e1882),(1,p 0x890838910830e1882),(2,p 0x84202108)] ?_
  decide +kernel

theorem step87747 : Forces 13 101 10 [1,0,7,0,4,8,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step149815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149816⟩, True.intro⟩, step149817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149818⟩, True.intro⟩, step149819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87748 : Forces 13 101 10 [1,0,7,0,4,8,6,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step42394 : Forces 13 101 9 [1,0,7,0,4,8,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87744⟩, True.intro⟩, step87745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87746⟩, step87747⟩, step87748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87749 : Forces 13 101 10 [1,0,7,0,4,0,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step228622 : Forces 13 101 12 [1,9,7,0,4,0,6,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step322172 : Forces 13 101 13 [1,9,7,11,4,0,6,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322173 : Forces 13 101 13 [1,9,7,11,4,12,6,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step389825 : Forces 13 101 14 [1,9,7,11,4,0,6,8,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step389826 : Forces 13 101 14 [1,9,7,11,4,13,6,8,12,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step389827 : Forces 13 101 14 [1,9,7,11,4,0,6,8,12,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step322174 : Forces 13 101 13 [1,9,7,11,4,0,6,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step389825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322175 : Forces 13 101 13 [1,9,7,11,4,0,6,8,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228623 : Forces 13 101 12 [1,9,7,11,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step322172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322173⟩, True.intro⟩, True.intro⟩, step322174⟩, step322175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228624 : Forces 13 101 12 [1,9,7,0,4,11,6,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step322176 : Forces 13 101 13 [1,9,7,0,4,0,6,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322177 : Forces 13 101 13 [1,9,7,12,4,0,6,8,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step322178 : Forces 13 101 13 [1,9,7,0,4,12,6,8,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step322179 : Forces 13 101 13 [1,9,7,0,4,0,6,8,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228625 : Forces 13 101 12 [1,9,7,0,4,0,6,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step322176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322177⟩, True.intro⟩, step322178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228626 : Forces 13 101 12 [1,9,7,0,4,0,6,8,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149820 : Forces 13 101 11 [1,9,7,0,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228623⟩, True.intro⟩, step228624⟩, True.intro⟩, True.intro⟩, step228625⟩, step228626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87750 : Forces 13 101 10 [1,9,7,0,4,0,6,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149820
  decide +kernel

theorem step87751 : Forces 13 101 10 [1,0,7,9,4,0,6,8,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x1964c4a0524e448314398818c3162882),(416,p 0x1964b4a04a4e448314398818c3162882),(417,p 0xcb24a50252722398a18c4162882)] ?_
  decide +kernel

theorem step87752 : Forces 13 101 10 [1,0,7,0,4,9,6,8,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e25261292911c83162882),(1,p 0x653252812938b10830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149821 : Forces 13 101 11 [1,0,7,0,4,0,6,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step149822 : Forces 13 101 11 [1,10,7,0,4,0,6,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step149823 : Forces 13 101 11 [1,0,7,10,4,0,6,8,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step149824 : Forces 13 101 11 [1,0,7,0,4,10,6,8,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step149825 : Forces 13 101 11 [1,0,7,0,4,0,6,8,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step87753 : Forces 13 101 10 [1,0,7,0,4,0,6,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step149821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149822⟩, True.intro⟩, step149823⟩, True.intro⟩, step149824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87754 : Forces 13 101 10 [1,0,7,0,4,0,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42395 : Forces 13 101 9 [1,0,7,0,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87750⟩, True.intro⟩, step87751⟩, True.intro⟩, step87752⟩, True.intro⟩, True.intro⟩, step87753⟩, step87754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87755 : Forces 13 101 10 [1,0,7,0,4,0,6,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step228627 : Forces 13 101 12 [1,9,7,0,4,0,6,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228628 : Forces 13 101 12 [1,9,7,11,4,0,6,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step228629 : Forces 13 101 12 [1,9,7,0,4,11,6,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step228630 : Forces 13 101 12 [1,9,7,0,4,0,6,11,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step228631 : Forces 13 101 12 [1,9,7,0,4,0,6,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149826 : Forces 13 101 11 [1,9,7,0,4,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step228627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228628⟩, True.intro⟩, step228629⟩, True.intro⟩, step228630⟩, True.intro⟩, step228631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87756 : Forces 13 101 10 [1,9,7,0,4,0,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149826
  decide +kernel

theorem step87757 : Forces 13 101 10 [1,0,7,9,4,0,6,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step149827 : Forces 13 101 11 [1,0,7,0,4,9,6,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step322180 : Forces 13 101 13 [1,10,7,0,4,9,6,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322181 : Forces 13 101 13 [1,10,7,12,4,9,6,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step322182 : Forces 13 101 13 [1,10,7,0,4,9,6,12,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step322183 : Forces 13 101 13 [1,10,7,0,4,9,6,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228632 : Forces 13 101 12 [1,10,7,0,4,9,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step322180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322182⟩, True.intro⟩, step322183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149828 : Forces 13 101 11 [1,10,7,0,4,9,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step228632
  decide +kernel

theorem step149829 : Forces 13 101 11 [1,0,7,10,4,9,6,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step228633 : Forces 13 101 12 [1,0,7,0,4,9,6,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step228634 : Forces 13 101 12 [1,11,7,0,4,9,6,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step228635 : Forces 13 101 12 [1,0,7,11,4,9,6,10,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step228636 : Forces 13 101 12 [1,0,7,0,4,9,6,10,8,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149830 : Forces 13 101 11 [1,0,7,0,4,9,6,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step228633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228634⟩, True.intro⟩, step228635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149831 : Forces 13 101 11 [1,0,7,0,4,9,6,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87758 : Forces 13 101 10 [1,0,7,0,4,9,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step149827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149828⟩, True.intro⟩, step149829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149830⟩, True.intro⟩, step149831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149832 : Forces 13 101 11 [1,0,7,0,4,0,6,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step149833 : Forces 13 101 11 [1,10,7,0,4,0,6,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step149834 : Forces 13 101 11 [1,0,7,10,4,0,6,9,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step149835 : Forces 13 101 11 [1,0,7,0,4,10,6,9,8,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882)] ?_
  decide +kernel

theorem step149836 : Forces 13 101 11 [1,0,7,0,4,0,6,9,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87759 : Forces 13 101 10 [1,0,7,0,4,0,6,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step149832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149833⟩, True.intro⟩, step149834⟩, True.intro⟩, step149835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87760 : Forces 13 101 10 [1,0,7,0,4,0,6,0,8,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42396 : Forces 13 101 9 [1,0,7,0,4,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87756⟩, True.intro⟩, step87757⟩, True.intro⟩, step87758⟩, True.intro⟩, step87759⟩, True.intro⟩, step87760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87761 : Forces 13 101 10 [1,0,7,0,4,0,6,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step322184 : Forces 13 101 13 [1,9,7,0,4,0,6,0,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step322185 : Forces 13 101 13 [1,9,7,12,4,0,6,0,0,8,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step322186 : Forces 13 101 13 [1,9,7,0,4,12,6,0,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step425802 : Forces 13 101 15 [1,9,7,0,4,0,6,12,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step425803 : Forces 13 101 15 [1,9,7,14,4,0,6,12,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step425804 : Forces 13 101 15 [1,9,7,0,4,14,6,12,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step425805 : Forces 13 101 15 [1,9,7,0,4,0,6,12,14,8,3,2] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step389828 : Forces 13 101 14 [1,9,7,0,4,0,6,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step425802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425803⟩, True.intro⟩, step425804⟩, True.intro⟩, True.intro⟩, step425805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322187 : Forces 13 101 13 [1,9,7,0,4,0,6,12,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step389828
  decide +kernel

theorem step322188 : Forces 13 101 13 [1,9,7,0,4,0,6,0,12,8,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x990838f18c5162906),(1666,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step228637 : Forces 13 101 12 [1,9,7,0,4,0,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step322184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322185⟩, True.intro⟩, step322186⟩, True.intro⟩, step322187⟩, step322188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149837 : Forces 13 101 11 [1,9,7,0,4,0,6,0,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step228637
  decide +kernel

theorem step87762 : Forces 13 101 10 [1,9,7,0,4,0,6,0,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step149837
  decide +kernel

theorem step87763 : Forces 13 101 10 [1,0,7,9,4,0,6,0,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step87764 : Forces 13 101 10 [1,0,7,0,4,9,6,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step149838 : Forces 13 101 11 [1,0,7,0,4,0,6,9,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step149839 : Forces 13 101 11 [1,10,7,0,4,0,6,9,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step149840 : Forces 13 101 11 [1,0,7,10,4,0,6,9,0,8,3,2] [] Required := by
  refine priced 10000 [(221,p 0x64c4a0624e44831441881cc3162882),(441,p 0x64c4a0524e44831441881cc3162882),(220,p 0x64c4a0524e448314398818c3162882),(736,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step149841 : Forces 13 101 11 [1,0,7,0,4,10,6,9,0,8,3,2] [] Required := by
  refine priced 16 [(1,p 0xc92940d14830e1882),(2,p 0xc92940b14830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step149842 : Forces 13 101 11 [1,0,7,0,4,0,6,9,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step87765 : Forces 13 101 10 [1,0,7,0,4,0,6,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step149838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149839⟩, True.intro⟩, step149840⟩, True.intro⟩, step149841⟩, True.intro⟩, True.intro⟩, step149842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87766 : Forces 13 101 10 [1,0,7,0,4,0,6,0,9,8,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42397 : Forces 13 101 9 [1,0,7,0,4,0,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step87761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87762⟩, True.intro⟩, step87763⟩, True.intro⟩, step87764⟩, True.intro⟩, step87765⟩, step87766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19157 : Forces 13 101 8 [1,0,7,0,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42392⟩, True.intro⟩, step42393⟩, True.intro⟩, step42394⟩, True.intro⟩, step42395⟩, step42396⟩, step42397⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
