import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42505 : Forces 13 101 9 [1,0,0,0,4,0,0,7,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d320c51e5962882),(1,p 0x3262924d11cc51a4922082),(1,p 0x629444f18c51638e1882)] ?_
  decide +kernel

theorem step150142 : Forces 13 101 11 [1,8,0,0,4,0,0,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step229099 : Forces 13 101 12 [1,8,10,0,4,0,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step322862 : Forces 13 101 13 [1,8,10,11,4,0,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step322863 : Forces 13 101 13 [1,8,10,11,4,12,0,7,6,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step322864 : Forces 13 101 13 [1,8,10,11,4,0,12,7,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step322865 : Forces 13 101 13 [1,8,10,11,4,0,0,7,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step229100 : Forces 13 101 12 [1,8,10,11,4,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step322862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322863⟩, step322864⟩, True.intro⟩, True.intro⟩, step322865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322866 : Forces 13 101 13 [1,8,10,0,4,11,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322867 : Forces 13 101 13 [1,8,10,12,4,11,0,7,6,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step322868 : Forces 13 101 13 [1,8,10,0,4,11,12,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step322869 : Forces 13 101 13 [1,8,10,0,4,11,0,7,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229101 : Forces 13 101 12 [1,8,10,0,4,11,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step322866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322867⟩, True.intro⟩, True.intro⟩, step322868⟩, True.intro⟩, True.intro⟩, step322869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229102 : Forces 13 101 12 [1,8,10,0,4,0,11,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step229103 : Forces 13 101 12 [1,8,10,0,4,0,0,7,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x134c831478a41852082902),(1,p 0x1344731468841842082102),(1,p 0x113c63142908)] ?_
  decide +kernel

theorem step150143 : Forces 13 101 11 [1,8,10,0,4,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step229099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229100⟩, True.intro⟩, step229101⟩, step229102⟩, True.intro⟩, True.intro⟩, step229103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229104 : Forces 13 101 12 [1,8,0,10,4,0,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step229105 : Forces 13 101 12 [1,8,11,10,4,0,0,7,6,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699062873103186),(370,p 0x19314918a4134483143188)] ?_
  decide +kernel

theorem step322870 : Forces 13 101 13 [1,8,0,10,4,11,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322871 : Forces 13 101 13 [1,8,12,10,4,11,0,7,6,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step322872 : Forces 13 101 13 [1,8,0,10,4,11,12,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step322873 : Forces 13 101 13 [1,8,0,10,4,11,0,7,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229106 : Forces 13 101 12 [1,8,0,10,4,11,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step322870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322872⟩, True.intro⟩, True.intro⟩, step322873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322874 : Forces 13 101 13 [1,8,0,10,4,0,11,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step442132 : Forces 13 101 16 [1,8,12,10,4,0,11,7,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442133 : Forces 13 101 16 [1,8,12,10,4,15,11,7,6,0,3,2] [] Required := by
  refine collision 2 5 5 7 26 ?_
  decide +kernel

theorem step442134 : Forces 13 101 16 [1,8,12,10,4,0,11,7,6,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step426011 : Forces 13 101 15 [1,8,12,10,4,0,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step442132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390188 : Forces 13 101 14 [1,8,12,10,4,0,11,7,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step426011
  decide +kernel

theorem step322875 : Forces 13 101 13 [1,8,12,10,4,0,11,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step390188
  decide +kernel

theorem step322876 : Forces 13 101 13 [1,8,0,10,4,12,11,7,6,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322877 : Forces 13 101 13 [1,8,0,10,4,0,11,7,6,12,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step229107 : Forces 13 101 12 [1,8,0,10,4,0,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step322874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322875⟩, True.intro⟩, True.intro⟩, step322876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229108 : Forces 13 101 12 [1,8,0,10,4,0,0,7,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step150144 : Forces 13 101 11 [1,8,0,10,4,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step229104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229105⟩, True.intro⟩, True.intro⟩, step229106⟩, step229107⟩, True.intro⟩, True.intro⟩, step229108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229109 : Forces 13 101 12 [1,8,0,0,4,10,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step322878 : Forces 13 101 13 [1,8,11,0,4,10,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322879 : Forces 13 101 13 [1,8,11,12,4,10,0,7,6,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step322880 : Forces 13 101 13 [1,8,11,0,4,10,12,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step322881 : Forces 13 101 13 [1,8,11,0,4,10,0,7,6,12,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x88e73073943108),(1428,p 0x3c73982908),(1429,p 0x739c2908)] ?_
  decide +kernel

theorem step229110 : Forces 13 101 12 [1,8,11,0,4,10,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step322878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322879⟩, True.intro⟩, True.intro⟩, step322880⟩, True.intro⟩, True.intro⟩, step322881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322882 : Forces 13 101 13 [1,8,0,11,4,10,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322883 : Forces 13 101 13 [1,8,12,11,4,10,0,7,6,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step322884 : Forces 13 101 13 [1,8,0,11,4,10,12,7,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step322885 : Forces 13 101 13 [1,8,0,11,4,10,0,7,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step229111 : Forces 13 101 12 [1,8,0,11,4,10,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step322882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322884⟩, True.intro⟩, True.intro⟩, step322885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322886 : Forces 13 101 13 [1,8,0,0,4,10,11,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322887 : Forces 13 101 13 [1,8,12,0,4,10,11,7,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step322888 : Forces 13 101 13 [1,8,0,12,4,10,11,7,6,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322889 : Forces 13 101 13 [1,8,0,0,4,10,11,7,6,12,3,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step229112 : Forces 13 101 12 [1,8,0,0,4,10,11,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step322886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322887⟩, step322888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229113 : Forces 13 101 12 [1,8,0,0,4,10,0,7,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150145 : Forces 13 101 11 [1,8,0,0,4,10,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step229109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229110⟩, step229111⟩, True.intro⟩, True.intro⟩, step229112⟩, True.intro⟩, True.intro⟩, step229113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229114 : Forces 13 101 12 [1,8,0,0,4,0,10,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step322890 : Forces 13 101 13 [1,8,11,0,4,0,10,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322891 : Forces 13 101 13 [1,8,11,12,4,0,10,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step426012 : Forces 13 101 15 [1,8,11,0,4,12,10,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426013 : Forces 13 101 15 [1,8,11,14,4,12,10,7,6,0,3,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step426014 : Forces 13 101 15 [1,8,11,0,4,12,10,7,6,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step390189 : Forces 13 101 14 [1,8,11,0,4,12,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step426012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322892 : Forces 13 101 13 [1,8,11,0,4,12,10,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step390189
  decide +kernel

theorem step322893 : Forces 13 101 13 [1,8,11,0,4,0,10,7,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step229115 : Forces 13 101 12 [1,8,11,0,4,0,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step322890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322891⟩, True.intro⟩, step322892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229116 : Forces 13 101 12 [1,8,0,11,4,0,10,7,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c9314398834518828c2),(454,p 0xc98a48c520528e4c9314398834518828c2)] ?_
  decide +kernel

theorem step229117 : Forces 13 101 12 [1,8,0,0,4,11,10,7,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step229118 : Forces 13 101 12 [1,8,0,0,4,0,10,7,6,11,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step150146 : Forces 13 101 11 [1,8,0,0,4,0,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step229114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229115⟩, step229116⟩, True.intro⟩, step229117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150147 : Forces 13 101 11 [1,8,0,0,4,0,0,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step88000 : Forces 13 101 10 [1,8,0,0,4,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step150142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150143⟩, step150144⟩, True.intro⟩, step150145⟩, step150146⟩, True.intro⟩, True.intro⟩, step150147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42506 : Forces 13 101 9 [1,8,0,0,4,0,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88000
  decide +kernel

theorem step88001 : Forces 13 101 10 [1,0,8,0,4,0,0,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step229119 : Forces 13 101 12 [1,9,8,0,4,0,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step229120 : Forces 13 101 12 [1,9,8,11,4,0,0,7,6,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c5209a6418a1cc40c61863083182),(833,p 0x32629231482689062863103186)] ?_
  decide +kernel

theorem step322894 : Forces 13 101 13 [1,9,8,0,4,11,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322895 : Forces 13 101 13 [1,9,8,12,4,11,0,7,6,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xc98a48c520992730939439c8),(3,p 0x64c5245a904c939839ca)] ?_
  decide +kernel

theorem step426015 : Forces 13 101 15 [1,9,8,0,4,11,12,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426016 : Forces 13 101 15 [1,9,8,14,4,11,12,7,6,0,3,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step426017 : Forces 13 101 15 [1,9,8,0,4,11,12,7,6,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step390190 : Forces 13 101 14 [1,9,8,0,4,11,12,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step426015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322896 : Forces 13 101 13 [1,9,8,0,4,11,12,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step390190
  decide +kernel

theorem step322897 : Forces 13 101 13 [1,9,8,0,4,11,0,7,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229121 : Forces 13 101 12 [1,9,8,0,4,11,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step322894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322895⟩, True.intro⟩, True.intro⟩, step322896⟩, True.intro⟩, True.intro⟩, step322897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229122 : Forces 13 101 12 [1,9,8,0,4,0,11,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step229123 : Forces 13 101 12 [1,9,8,0,4,0,0,7,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150148 : Forces 13 101 11 [1,9,8,0,4,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step229119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229120⟩, True.intro⟩, step229121⟩, step229122⟩, True.intro⟩, True.intro⟩, step229123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88002 : Forces 13 101 10 [1,9,8,0,4,0,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150148
  decide +kernel

theorem step88003 : Forces 13 101 10 [1,0,8,9,4,0,0,7,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step88004 : Forces 13 101 10 [1,0,8,0,4,9,0,7,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step88005 : Forces 13 101 10 [1,0,8,0,4,0,9,7,6,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0x19314918a40c51c99262911c83162882),(285,p 0x19314918a40c51c992628f1883162882),(286,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step88006 : Forces 13 101 10 [1,0,8,0,4,0,0,7,6,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step42507 : Forces 13 101 9 [1,0,8,0,4,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step88001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88002⟩, True.intro⟩, step88003⟩, True.intro⟩, step88004⟩, step88005⟩, True.intro⟩, True.intro⟩, step88006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42508 : Forces 13 101 9 [1,0,0,8,4,0,0,7,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step88007 : Forces 13 101 10 [1,0,0,0,4,8,0,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step229124 : Forces 13 101 12 [1,9,0,0,4,8,0,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step426018 : Forces 13 101 15 [1,9,11,0,4,8,0,7,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426019 : Forces 13 101 15 [1,9,11,14,4,8,0,7,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step426020 : Forces 13 101 15 [1,9,11,0,4,8,14,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step426021 : Forces 13 101 15 [1,9,11,0,4,8,0,7,6,14,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step390191 : Forces 13 101 14 [1,9,11,0,4,8,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step426018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426019⟩, True.intro⟩, True.intro⟩, step426020⟩, True.intro⟩, True.intro⟩, step426021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322898 : Forces 13 101 13 [1,9,11,0,4,8,0,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step390191
  decide +kernel

theorem step229125 : Forces 13 101 12 [1,9,11,0,4,8,0,7,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322898
  decide +kernel

theorem step229126 : Forces 13 101 12 [1,9,0,11,4,8,0,7,6,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step229127 : Forces 13 101 12 [1,9,0,0,4,8,11,7,6,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a38f34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step229128 : Forces 13 101 12 [1,9,0,0,4,8,0,7,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step150149 : Forces 13 101 11 [1,9,0,0,4,8,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step229124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229125⟩, step229126⟩, True.intro⟩, True.intro⟩, step229127⟩, True.intro⟩, True.intro⟩, step229128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88008 : Forces 13 101 10 [1,9,0,0,4,8,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150149
  decide +kernel

theorem step88009 : Forces 13 101 10 [1,0,9,0,4,8,0,7,6,0,3,2] [] Required := by
  refine priced 10000 [(889,p 0x19314918a41324e612728d1883162882),(222,p 0x19314918a41324e612728d14830e1882)] ?_
  decide +kernel

theorem step88010 : Forces 13 101 10 [1,0,0,9,4,8,0,7,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step88011 : Forces 13 101 10 [1,0,0,0,4,8,9,7,6,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step88012 : Forces 13 101 10 [1,0,0,0,4,8,0,7,6,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42509 : Forces 13 101 9 [1,0,0,0,4,8,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step88007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88008⟩, step88009⟩, step88010⟩, True.intro⟩, True.intro⟩, step88011⟩, True.intro⟩, True.intro⟩, step88012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42510 : Forces 13 101 9 [1,0,0,0,4,0,8,7,6,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a39324c51e6962882)] ?_
  decide +kernel

theorem step42511 : Forces 13 101 9 [1,0,0,0,4,0,0,7,6,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step19177 : Forces 13 101 8 [1,0,0,0,4,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step42505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42506⟩, step42507⟩, step42508⟩, True.intro⟩, step42509⟩, step42510⟩, True.intro⟩, True.intro⟩, step42511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19178 : Forces 13 101 8 [1,0,0,0,4,0,0,0,6,7,3,2] [] Required := by
  refine priced 10000 [(294,p 0x1965320c51e6962882),(294,p 0x194d11cc51e5962882),(294,p 0x1344f1cc51a58e1882),(883,p 0x1344f18c51638e1882),(294,p 0x113cf18c51638a1082)] ?_
  decide +kernel

end Pure13L101
