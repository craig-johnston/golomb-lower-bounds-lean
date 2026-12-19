import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13869 : Forces 13 101 8 [1,0,5,0,0,0,0,3,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step13870 : Forces 13 101 8 [1,7,5,0,0,0,0,3,0,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x174c94a089a6922106)] ?_
  decide +kernel

theorem step13871 : Forces 13 101 8 [1,0,5,7,0,0,0,3,0,0,2,4] [] Required := by
  refine priced 10002 [(179,p 0x6593128329a241481ca3162882),(267,p 0x6593128269a2314818a3162882),(447,p 0x6592d282689e314814a3122082),(178,p 0x65325282689a294814a3122082),(268,p 0x65325282289a294814a3122082),(179,p 0x32992941144d14a4122082)] ?_
  decide +kernel

theorem step30129 : Forces 13 101 9 [1,0,5,0,7,0,0,3,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step117885 : Forces 13 101 11 [1,8,5,0,7,0,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step117886 : Forces 13 101 11 [1,8,5,10,7,0,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step187943 : Forces 13 101 12 [1,8,5,0,7,10,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step187944 : Forces 13 101 12 [1,8,5,11,7,10,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step187945 : Forces 13 101 12 [1,8,5,0,7,10,11,3,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step187946 : Forces 13 101 12 [1,8,5,0,7,10,0,3,11,0,2,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step187947 : Forces 13 101 12 [1,8,5,0,7,10,0,3,0,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step117887 : Forces 13 101 11 [1,8,5,0,7,10,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step187943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187944⟩, True.intro⟩, True.intro⟩, step187945⟩, True.intro⟩, step187946⟩, step187947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117888 : Forces 13 101 11 [1,8,5,0,7,0,10,3,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step117889 : Forces 13 101 11 [1,8,5,0,7,0,0,3,10,0,2,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step117890 : Forces 13 101 11 [1,8,5,0,7,0,0,3,0,10,2,4] [] Required := by
  refine priced 9 [(1,p 0x2a4a5044f18c5162106),(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142908),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step63862 : Forces 13 101 10 [1,8,5,0,7,0,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117886⟩, True.intro⟩, step117887⟩, step117888⟩, True.intro⟩, step117889⟩, step117890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30130 : Forces 13 101 9 [1,8,5,0,7,0,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63862
  decide +kernel

theorem step30131 : Forces 13 101 9 [1,0,5,8,7,0,0,3,0,0,2,4] [] Required := by
  refine priced 10000 [(411,p 0x32c9894154c8314318818c3162882),(222,p 0x32c9894134c8314318818c3162882),(126,p 0x1964b4a09a2418a18c4162882),(159,p 0xcae52504d120c5162882),(601,p 0xca64a5045118c50e1882),(32,p 0x32992941118c60e1882),(31,p 0xa92949118c60e1882)] ?_
  decide +kernel

theorem step63863 : Forces 13 101 10 [1,0,5,0,7,8,0,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63864 : Forces 13 101 10 [1,9,5,0,7,8,0,3,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step63865 : Forces 13 101 10 [1,0,5,9,7,8,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63866 : Forces 13 101 10 [1,0,5,0,7,8,9,3,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63867 : Forces 13 101 10 [1,0,5,0,7,8,0,3,9,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63868 : Forces 13 101 10 [1,0,5,0,7,8,0,3,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step30132 : Forces 13 101 9 [1,0,5,0,7,8,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63864⟩, True.intro⟩, step63865⟩, True.intro⟩, True.intro⟩, step63866⟩, True.intro⟩, step63867⟩, step63868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63869 : Forces 13 101 10 [1,0,5,0,7,0,8,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step275836 : Forces 13 101 13 [1,9,5,0,7,0,8,3,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step275837 : Forces 13 101 13 [1,9,5,12,7,0,8,3,0,0,2,4] [] Required := by
  refine priced 4 [(1,p 0xcaa4a50252722318a)] ?_
  decide +kernel

theorem step275838 : Forces 13 101 13 [1,9,5,0,7,12,8,3,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step275839 : Forces 13 101 13 [1,9,5,0,7,0,8,3,12,0,2,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step275840 : Forces 13 101 13 [1,9,5,0,7,0,8,3,0,12,2,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step187948 : Forces 13 101 12 [1,9,5,0,7,0,8,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step275836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275837⟩, True.intro⟩, step275838⟩, True.intro⟩, True.intro⟩, step275839⟩, step275840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117891 : Forces 13 101 11 [1,9,5,0,7,0,8,3,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step187948
  decide +kernel

theorem step63870 : Forces 13 101 10 [1,9,5,0,7,0,8,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117891
  decide +kernel

theorem step63871 : Forces 13 101 10 [1,0,5,9,7,0,8,3,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63872 : Forces 13 101 10 [1,0,5,0,7,9,8,3,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63873 : Forces 13 101 10 [1,0,5,0,7,0,8,3,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63874 : Forces 13 101 10 [1,0,5,0,7,0,8,3,0,9,2,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step30133 : Forces 13 101 9 [1,0,5,0,7,0,8,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63870⟩, True.intro⟩, step63871⟩, True.intro⟩, step63872⟩, True.intro⟩, True.intro⟩, step63873⟩, step63874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30134 : Forces 13 101 9 [1,0,5,0,7,0,0,3,8,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step30135 : Forces 13 101 9 [1,0,5,0,7,0,0,3,0,8,2,4] [] Required := by
  refine priced 10001 [(227,p 0x1931282e890628d1883162882),(228,p 0x19312826890628d1883162882),(454,p 0x19312826890628d1483122082),(682,p 0x1325282288c628b10830e1882),(227,p 0x89a318a10840e1882)] ?_
  decide +kernel

theorem step13872 : Forces 13 101 8 [1,0,5,0,7,0,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step30129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30130⟩, True.intro⟩, step30131⟩, True.intro⟩, step30132⟩, step30133⟩, True.intro⟩, step30134⟩, step30135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30136 : Forces 13 101 9 [1,0,5,0,0,7,0,3,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step117892 : Forces 13 101 11 [1,8,5,0,0,7,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step117893 : Forces 13 101 11 [1,8,5,10,0,7,0,3,0,0,2,4] [] Required := by
  refine priced 9999 [(612,p 0x1964c4a0992731118a40c51852882942),(204,p 0x32992941320e61a2948),(613,p 0x3299294111ce61a2948),(204,p 0x2e99294111ce61a2948),(816,p 0x2e992940839c294a)] ?_
  decide +kernel

theorem step187949 : Forces 13 101 12 [1,8,5,0,10,7,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step187950 : Forces 13 101 12 [1,8,5,11,10,7,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step187951 : Forces 13 101 12 [1,8,5,0,10,7,11,3,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step187952 : Forces 13 101 12 [1,8,5,0,10,7,0,3,11,0,2,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step187953 : Forces 13 101 12 [1,8,5,0,10,7,0,3,0,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step117894 : Forces 13 101 11 [1,8,5,0,10,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step187949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187950⟩, True.intro⟩, True.intro⟩, step187951⟩, True.intro⟩, step187952⟩, step187953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117895 : Forces 13 101 11 [1,8,5,0,0,7,10,3,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step117896 : Forces 13 101 11 [1,8,5,0,0,7,0,3,10,0,2,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step117897 : Forces 13 101 11 [1,8,5,0,0,7,0,3,0,10,2,4] [] Required := by
  refine priced 2 [(1,p 0x992940839c6922106)] ?_
  decide +kernel

theorem step63875 : Forces 13 101 10 [1,8,5,0,0,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step117892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117893⟩, step117894⟩, True.intro⟩, step117895⟩, True.intro⟩, step117896⟩, step117897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30137 : Forces 13 101 9 [1,8,5,0,0,7,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63875
  decide +kernel

theorem step30138 : Forces 13 101 9 [1,0,5,8,0,7,0,3,0,0,2,4] [] Required := by
  refine priced 50 [(1,p 0x32c98941324e622394818a3162882),(2,p 0x32c98941324e622394818a3122082),(1,p 0x32c98941324e61e314818a3122082),(2,p 0x32a92941120e61a294814a3122082),(2,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step63876 : Forces 13 101 10 [1,0,5,0,8,7,0,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63877 : Forces 13 101 10 [1,9,5,0,8,7,0,3,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step63878 : Forces 13 101 10 [1,0,5,9,8,7,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63879 : Forces 13 101 10 [1,0,5,0,8,7,9,3,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63880 : Forces 13 101 10 [1,0,5,0,8,7,0,3,9,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63881 : Forces 13 101 10 [1,0,5,0,8,7,0,3,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step30139 : Forces 13 101 9 [1,0,5,0,8,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63877⟩, True.intro⟩, step63878⟩, True.intro⟩, True.intro⟩, step63879⟩, True.intro⟩, step63880⟩, step63881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30140 : Forces 13 101 9 [1,0,5,0,0,7,8,3,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step30141 : Forces 13 101 9 [1,0,5,0,0,7,0,3,8,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d1883122082)] ?_
  decide +kernel

theorem step30142 : Forces 13 101 9 [1,0,5,0,0,7,0,3,0,8,2,4] [] Required := by
  refine priced 10001 [(1000,p 0x1931282641cc44d1883122082),(667,p 0x25292241cc34910830e1882),(333,p 0x94a439ce34910830e1882)] ?_
  decide +kernel

theorem step13873 : Forces 13 101 8 [1,0,5,0,0,7,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step30136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30137⟩, True.intro⟩, step30138⟩, step30139⟩, True.intro⟩, step30140⟩, True.intro⟩, step30141⟩, step30142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30143 : Forces 13 101 9 [1,0,5,0,0,0,7,3,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step30144 : Forces 13 101 9 [1,8,5,0,0,0,7,3,0,0,2,4] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step30145 : Forces 13 101 9 [1,0,5,8,0,0,7,3,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x32c98940c49c9a241481ca3162882),(666,p 0xca64a5044b14a4122082)] ?_
  decide +kernel

theorem step63882 : Forces 13 101 10 [1,0,5,0,8,0,7,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63883 : Forces 13 101 10 [1,9,5,0,8,0,7,3,0,0,2,4] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step63884 : Forces 13 101 10 [1,0,5,9,8,0,7,3,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63885 : Forces 13 101 10 [1,0,5,0,8,9,7,3,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63886 : Forces 13 101 10 [1,0,5,0,8,0,7,3,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63887 : Forces 13 101 10 [1,0,5,0,8,0,7,3,0,9,2,4] [] Required := by
  refine priced 10000 [(385,p 0xc98940b49c990628f1883162882),(192,p 0xc98940b49c990628d1883162882),(192,p 0xc98940b49c890628d1883162882),(962,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step30146 : Forces 13 101 9 [1,0,5,0,8,0,7,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63883⟩, True.intro⟩, step63884⟩, True.intro⟩, step63885⟩, True.intro⟩, True.intro⟩, step63886⟩, step63887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30147 : Forces 13 101 9 [1,0,5,0,0,8,7,3,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step30148 : Forces 13 101 9 [1,0,5,0,0,0,7,3,8,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a3934cd1883162882),(834,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step30149 : Forces 13 101 9 [1,0,5,0,0,0,7,3,0,8,2,4] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step13874 : Forces 13 101 8 [1,0,5,0,0,0,7,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step30143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30144⟩, True.intro⟩, step30145⟩, step30146⟩, step30147⟩, True.intro⟩, True.intro⟩, step30148⟩, step30149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13875 : Forces 13 101 8 [1,0,5,0,0,0,0,3,7,0,2,4] [] Required := by
  refine priced 10003 [(263,p 0x64c52462905d34cd1883162882),(526,p 0x64c52462904d344d1883162882),(264,p 0x64c52462904d33cb1483122082),(263,p 0x44f2c910830e1882),(263,p 0x3cd14a50e1882)] ?_
  decide +kernel

theorem step13876 : Forces 13 101 8 [1,0,5,0,0,0,0,3,0,7,2,4] [] Required := by
  refine priced 10 [(1,p 0x3262504d144d1483122082),(1,p 0x4a5244f34b10830e1882)] ?_
  decide +kernel

theorem step6656 : Forces 13 101 7 [1,0,5,0,0,0,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step13869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13870⟩, True.intro⟩, step13871⟩, step13872⟩, step13873⟩, step13874⟩, True.intro⟩, step13875⟩, step13876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2727 : Forces 13 101 6 [1,0,5,0,0,0,0,3,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6656
  decide +kernel

end Pure13L101
