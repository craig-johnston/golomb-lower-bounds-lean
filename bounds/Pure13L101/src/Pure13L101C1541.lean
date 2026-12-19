import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42002 : Forces 13 101 9 [1,0,4,7,0,0,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a2394814a3162882),(1,p 0x3262924d344f18a4122082),(1,p 0x62944d13cd14a40e1882)] ?_
  decide +kernel

theorem step42003 : Forces 13 101 9 [1,8,4,7,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step42004 : Forces 13 101 9 [1,0,4,7,8,0,0,0,6,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step42005 : Forces 13 101 9 [1,0,4,7,0,8,0,0,6,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d320e61a314818a3122082),(1,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step86854 : Forces 13 101 10 [1,0,4,7,0,0,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step86855 : Forces 13 101 10 [1,9,4,7,0,0,8,0,6,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1931492a4a0e4cf18a40a51852882942),(769,p 0x64c524992838f3462902946),(1539,p 0x8420318c)] ?_
  decide +kernel

theorem step86856 : Forces 13 101 10 [1,0,4,7,9,0,8,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step86857 : Forces 13 101 10 [1,0,4,7,0,9,8,0,6,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step148391 : Forces 13 101 11 [1,0,4,7,0,0,8,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148392 : Forces 13 101 11 [1,10,4,7,0,0,8,9,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148393 : Forces 13 101 11 [1,0,4,7,10,0,8,9,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step148394 : Forces 13 101 11 [1,0,4,7,0,10,8,9,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step148395 : Forces 13 101 11 [1,0,4,7,0,0,8,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86858 : Forces 13 101 10 [1,0,4,7,0,0,8,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step148391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148392⟩, True.intro⟩, True.intro⟩, step148393⟩, step148394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86859 : Forces 13 101 10 [1,0,4,7,0,0,8,0,6,9,3,2] [] Required := by
  refine priced 10002 [(357,p 0x64c41caa239481ca3162882),(179,p 0x64c41c8a239481ca3162882),(1071,p 0x22420e3cd14a40e1882),(357,p 0x890838f14a50e1882)] ?_
  decide +kernel

theorem step42006 : Forces 13 101 9 [1,0,4,7,0,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step86854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86855⟩, True.intro⟩, True.intro⟩, step86856⟩, step86857⟩, True.intro⟩, step86858⟩, True.intro⟩, step86859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86860 : Forces 13 101 10 [1,0,4,7,0,0,0,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step86861 : Forces 13 101 10 [1,9,4,7,0,0,0,8,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step86862 : Forces 13 101 10 [1,0,4,7,9,0,0,8,6,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step86863 : Forces 13 101 10 [1,0,4,7,0,9,0,8,6,0,3,2] [] Required := by
  refine priced 9998 [(333,p 0x19314918a41324e61e314818a3162882),(1000,p 0x19314914a41324e61e314818a3122082),(667,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step148396 : Forces 13 101 11 [1,0,4,7,0,0,9,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148397 : Forces 13 101 11 [1,10,4,7,0,0,9,8,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148398 : Forces 13 101 11 [1,0,4,7,10,0,9,8,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step318964 : Forces 13 101 13 [1,0,4,7,0,10,9,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318965 : Forces 13 101 13 [1,12,4,7,0,10,9,8,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step318966 : Forces 13 101 13 [1,0,4,7,12,10,9,8,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step318967 : Forces 13 101 13 [1,0,4,7,0,10,9,8,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226122 : Forces 13 101 12 [1,0,4,7,0,10,9,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step318964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318965⟩, True.intro⟩, True.intro⟩, step318966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148399 : Forces 13 101 11 [1,0,4,7,0,10,9,8,6,0,3,2] [] Required := by
  refine advance 2 4 ?_ step226122
  decide +kernel

theorem step148400 : Forces 13 101 11 [1,0,4,7,0,0,9,8,6,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step86864 : Forces 13 101 10 [1,0,4,7,0,0,9,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step148396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148397⟩, True.intro⟩, True.intro⟩, step148398⟩, step148399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86865 : Forces 13 101 10 [1,0,4,7,0,0,0,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42007 : Forces 13 101 9 [1,0,4,7,0,0,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step86860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86861⟩, True.intro⟩, True.intro⟩, step86862⟩, step86863⟩, step86864⟩, True.intro⟩, True.intro⟩, step86865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42008 : Forces 13 101 9 [1,0,4,7,0,0,0,0,6,8,3,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step19059 : Forces 13 101 8 [1,0,4,7,0,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42003⟩, True.intro⟩, True.intro⟩, step42004⟩, step42005⟩, step42006⟩, step42007⟩, True.intro⟩, step42008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42009 : Forces 13 101 9 [1,0,4,0,7,0,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step148401 : Forces 13 101 11 [1,8,4,0,7,0,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step148402 : Forces 13 101 11 [1,8,4,10,7,0,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step226123 : Forces 13 101 12 [1,8,4,0,7,10,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step226124 : Forces 13 101 12 [1,8,4,11,7,10,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step424659 : Forces 13 101 15 [1,8,4,0,7,10,11,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424660 : Forces 13 101 15 [1,8,4,14,7,10,11,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step441590 : Forces 13 101 16 [1,8,4,0,7,10,11,14,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441591 : Forces 13 101 16 [1,8,4,15,7,10,11,14,6,0,3,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step441592 : Forces 13 101 16 [1,8,4,0,7,10,11,14,6,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step424661 : Forces 13 101 15 [1,8,4,0,7,10,11,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step441590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424662 : Forces 13 101 15 [1,8,4,0,7,10,11,0,6,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step387797 : Forces 13 101 14 [1,8,4,0,7,10,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step424659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424661⟩, True.intro⟩, step424662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318968 : Forces 13 101 13 [1,8,4,0,7,10,11,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387797
  decide +kernel

theorem step226125 : Forces 13 101 12 [1,8,4,0,7,10,11,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318968
  decide +kernel

theorem step226126 : Forces 13 101 12 [1,8,4,0,7,10,0,11,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step226127 : Forces 13 101 12 [1,8,4,0,7,10,0,0,6,11,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step148403 : Forces 13 101 11 [1,8,4,0,7,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226124⟩, True.intro⟩, True.intro⟩, step226125⟩, step226126⟩, True.intro⟩, step226127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226128 : Forces 13 101 12 [1,8,4,0,7,0,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step226129 : Forces 13 101 12 [1,8,4,11,7,0,10,0,6,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step424663 : Forces 13 101 15 [1,8,4,0,7,11,10,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424664 : Forces 13 101 15 [1,8,4,14,7,11,10,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step441593 : Forces 13 101 16 [1,8,4,0,7,11,10,14,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441594 : Forces 13 101 16 [1,8,4,15,7,11,10,14,6,0,3,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step441595 : Forces 13 101 16 [1,8,4,0,7,11,10,14,6,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step424665 : Forces 13 101 15 [1,8,4,0,7,11,10,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step441593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424666 : Forces 13 101 15 [1,8,4,0,7,11,10,0,6,14,3,2] [] Required := by
  refine priced 3 [(1,p 0x132107162106)] ?_
  decide +kernel

theorem step387798 : Forces 13 101 14 [1,8,4,0,7,11,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step424663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424665⟩, True.intro⟩, step424666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318969 : Forces 13 101 13 [1,8,4,0,7,11,10,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387798
  decide +kernel

theorem step226130 : Forces 13 101 12 [1,8,4,0,7,11,10,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318969
  decide +kernel

theorem step424667 : Forces 13 101 15 [1,8,4,0,7,0,10,11,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424668 : Forces 13 101 15 [1,8,4,14,7,0,10,11,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step424669 : Forces 13 101 15 [1,8,4,0,7,14,10,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424670 : Forces 13 101 15 [1,8,4,0,7,0,10,11,6,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step387799 : Forces 13 101 14 [1,8,4,0,7,0,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step424667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424668⟩, True.intro⟩, step424669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318970 : Forces 13 101 13 [1,8,4,0,7,0,10,11,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387799
  decide +kernel

theorem step226131 : Forces 13 101 12 [1,8,4,0,7,0,10,11,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318970
  decide +kernel

theorem step226132 : Forces 13 101 12 [1,8,4,0,7,0,10,0,6,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x990838f1cc5162906),(1,p 0x1084063182108),(1,p 0x4210)] ?_
  decide +kernel

theorem step148404 : Forces 13 101 11 [1,8,4,0,7,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226129⟩, True.intro⟩, step226130⟩, True.intro⟩, step226131⟩, True.intro⟩, step226132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226133 : Forces 13 101 12 [1,8,4,0,7,0,0,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step226134 : Forces 13 101 12 [1,8,4,11,7,0,0,10,6,0,3,2] [] Required := by
  refine priced 25 [(2,p 0x32629231482699062873103186),(1,p 0x19314914a4133c73143188)] ?_
  decide +kernel

theorem step424671 : Forces 13 101 15 [1,8,4,0,7,11,0,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step424672 : Forces 13 101 15 [1,8,4,14,7,11,0,10,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step441596 : Forces 13 101 16 [1,8,4,0,7,11,14,10,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441597 : Forces 13 101 16 [1,8,4,15,7,11,14,10,6,0,3,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step441598 : Forces 13 101 16 [1,8,4,0,7,11,14,10,6,15,3,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step424673 : Forces 13 101 15 [1,8,4,0,7,11,14,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step441596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424674 : Forces 13 101 15 [1,8,4,0,7,11,0,10,6,14,3,2] [] Required := by
  refine priced 4 [(1,p 0x111ce6122106),(1,p 0x1ce7122106)] ?_
  decide +kernel

theorem step387800 : Forces 13 101 14 [1,8,4,0,7,11,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step424671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424672⟩, True.intro⟩, True.intro⟩, step424673⟩, True.intro⟩, True.intro⟩, step424674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318971 : Forces 13 101 13 [1,8,4,0,7,11,0,10,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387800
  decide +kernel

theorem step226135 : Forces 13 101 12 [1,8,4,0,7,11,0,10,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318971
  decide +kernel

theorem step424675 : Forces 13 101 15 [1,8,4,0,7,0,11,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424676 : Forces 13 101 15 [1,8,4,14,7,0,11,10,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step424677 : Forces 13 101 15 [1,8,4,0,7,14,11,10,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424678 : Forces 13 101 15 [1,8,4,0,7,0,11,10,6,14,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x44731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step387801 : Forces 13 101 14 [1,8,4,0,7,0,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step424675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424676⟩, True.intro⟩, step424677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318972 : Forces 13 101 13 [1,8,4,0,7,0,11,10,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387801
  decide +kernel

theorem step226136 : Forces 13 101 12 [1,8,4,0,7,0,11,10,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318972
  decide +kernel

theorem step226137 : Forces 13 101 12 [1,8,4,0,7,0,0,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step148405 : Forces 13 101 11 [1,8,4,0,7,0,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step226133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226134⟩, True.intro⟩, step226135⟩, step226136⟩, True.intro⟩, True.intro⟩, step226137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148406 : Forces 13 101 11 [1,8,4,0,7,0,0,0,6,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86866 : Forces 13 101 10 [1,8,4,0,7,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step148401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148402⟩, True.intro⟩, step148403⟩, step148404⟩, step148405⟩, True.intro⟩, step148406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42010 : Forces 13 101 9 [1,8,4,0,7,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86866
  decide +kernel

theorem step42011 : Forces 13 101 9 [1,0,4,8,7,0,0,0,6,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step86867 : Forces 13 101 10 [1,0,4,0,7,8,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step226138 : Forces 13 101 12 [1,9,4,0,7,8,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step226139 : Forces 13 101 12 [1,9,4,11,7,8,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step318973 : Forces 13 101 13 [1,9,4,0,7,8,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step318974 : Forces 13 101 13 [1,9,4,12,7,8,11,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step448407 : Forces 13 101 17 [1,9,4,0,7,8,11,12,6,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448408 : Forces 13 101 17 [1,9,4,16,7,8,11,12,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step448409 : Forces 13 101 17 [1,9,4,0,7,8,11,12,6,16,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step441599 : Forces 13 101 16 [1,9,4,0,7,8,11,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step448407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424679 : Forces 13 101 15 [1,9,4,0,7,8,11,12,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step441599
  decide +kernel

theorem step387802 : Forces 13 101 14 [1,9,4,0,7,8,11,12,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424679
  decide +kernel

theorem step318975 : Forces 13 101 13 [1,9,4,0,7,8,11,12,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387802
  decide +kernel

theorem step318976 : Forces 13 101 13 [1,9,4,0,7,8,11,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step226140 : Forces 13 101 12 [1,9,4,0,7,8,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step318973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318975⟩, True.intro⟩, step318976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318977 : Forces 13 101 13 [1,9,4,0,7,8,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318978 : Forces 13 101 13 [1,9,4,12,7,8,0,11,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448410 : Forces 13 101 17 [1,9,4,0,7,8,12,11,6,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448411 : Forces 13 101 17 [1,9,4,16,7,8,12,11,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step448412 : Forces 13 101 17 [1,9,4,0,7,8,12,11,6,16,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step441600 : Forces 13 101 16 [1,9,4,0,7,8,12,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step448410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424680 : Forces 13 101 15 [1,9,4,0,7,8,12,11,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step441600
  decide +kernel

theorem step387803 : Forces 13 101 14 [1,9,4,0,7,8,12,11,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424680
  decide +kernel

theorem step318979 : Forces 13 101 13 [1,9,4,0,7,8,12,11,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387803
  decide +kernel

theorem step318980 : Forces 13 101 13 [1,9,4,0,7,8,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226141 : Forces 13 101 12 [1,9,4,0,7,8,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step318977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318978⟩, True.intro⟩, True.intro⟩, step318979⟩, True.intro⟩, True.intro⟩, step318980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226142 : Forces 13 101 12 [1,9,4,0,7,8,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step148407 : Forces 13 101 11 [1,9,4,0,7,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226139⟩, True.intro⟩, True.intro⟩, step226140⟩, step226141⟩, True.intro⟩, step226142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86868 : Forces 13 101 10 [1,9,4,0,7,8,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148407
  decide +kernel

theorem step86869 : Forces 13 101 10 [1,0,4,9,7,8,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step148408 : Forces 13 101 11 [1,0,4,0,7,8,9,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step148409 : Forces 13 101 11 [1,10,4,0,7,8,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step148410 : Forces 13 101 11 [1,0,4,10,7,8,9,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step226143 : Forces 13 101 12 [1,0,4,0,7,8,9,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226144 : Forces 13 101 12 [1,11,4,0,7,8,9,10,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step226145 : Forces 13 101 12 [1,0,4,11,7,8,9,10,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step226146 : Forces 13 101 12 [1,0,4,0,7,8,9,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step148411 : Forces 13 101 11 [1,0,4,0,7,8,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step226143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226144⟩, True.intro⟩, step226145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148412 : Forces 13 101 11 [1,0,4,0,7,8,9,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step86870 : Forces 13 101 10 [1,0,4,0,7,8,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step148408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148409⟩, True.intro⟩, step148410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148411⟩, True.intro⟩, step148412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86871 : Forces 13 101 10 [1,0,4,0,7,8,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step86872 : Forces 13 101 10 [1,0,4,0,7,8,0,0,6,9,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step42012 : Forces 13 101 9 [1,0,4,0,7,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step86867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86868⟩, True.intro⟩, step86869⟩, True.intro⟩, True.intro⟩, step86870⟩, step86871⟩, True.intro⟩, step86872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86873 : Forces 13 101 10 [1,0,4,0,7,0,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step226147 : Forces 13 101 12 [1,9,4,0,7,0,8,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step226148 : Forces 13 101 12 [1,9,4,11,7,0,8,0,6,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step318981 : Forces 13 101 13 [1,9,4,0,7,11,8,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step318982 : Forces 13 101 13 [1,9,4,12,7,11,8,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step318983 : Forces 13 101 13 [1,9,4,0,7,11,8,12,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step318984 : Forces 13 101 13 [1,9,4,0,7,11,8,0,6,12,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step226149 : Forces 13 101 12 [1,9,4,0,7,11,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step318981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318983⟩, True.intro⟩, step318984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318985 : Forces 13 101 13 [1,9,4,0,7,0,8,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318986 : Forces 13 101 13 [1,9,4,12,7,0,8,11,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step318987 : Forces 13 101 13 [1,9,4,0,7,12,8,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step318988 : Forces 13 101 13 [1,9,4,0,7,0,8,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226150 : Forces 13 101 12 [1,9,4,0,7,0,8,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step318985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318986⟩, True.intro⟩, step318987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226151 : Forces 13 101 12 [1,9,4,0,7,0,8,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step148413 : Forces 13 101 11 [1,9,4,0,7,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226148⟩, True.intro⟩, step226149⟩, True.intro⟩, step226150⟩, True.intro⟩, step226151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86874 : Forces 13 101 10 [1,9,4,0,7,0,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148413
  decide +kernel

theorem step86875 : Forces 13 101 10 [1,0,4,9,7,0,8,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step148414 : Forces 13 101 11 [1,0,4,0,7,9,8,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step318989 : Forces 13 101 13 [1,10,4,0,7,9,8,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step318990 : Forces 13 101 13 [1,10,4,12,7,9,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step387804 : Forces 13 101 14 [1,10,4,0,7,9,8,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step387805 : Forces 13 101 14 [1,10,4,13,7,9,8,12,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step387806 : Forces 13 101 14 [1,10,4,0,7,9,8,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step318991 : Forces 13 101 13 [1,10,4,0,7,9,8,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step387804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318992 : Forces 13 101 13 [1,10,4,0,7,9,8,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226152 : Forces 13 101 12 [1,10,4,0,7,9,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step318989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318991⟩, True.intro⟩, step318992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148415 : Forces 13 101 11 [1,10,4,0,7,9,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226152
  decide +kernel

theorem step148416 : Forces 13 101 11 [1,0,4,10,7,9,8,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step148417 : Forces 13 101 11 [1,0,4,0,7,9,8,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step148418 : Forces 13 101 11 [1,0,4,0,7,9,8,0,6,10,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step86876 : Forces 13 101 10 [1,0,4,0,7,9,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step148414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148415⟩, True.intro⟩, step148416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148417⟩, True.intro⟩, step148418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148419 : Forces 13 101 11 [1,0,4,0,7,0,8,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148420 : Forces 13 101 11 [1,10,4,0,7,0,8,9,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148421 : Forces 13 101 11 [1,0,4,10,7,0,8,9,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step148422 : Forces 13 101 11 [1,0,4,0,7,10,8,9,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step148423 : Forces 13 101 11 [1,0,4,0,7,0,8,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86877 : Forces 13 101 10 [1,0,4,0,7,0,8,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step148419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148420⟩, True.intro⟩, step148421⟩, True.intro⟩, step148422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86878 : Forces 13 101 10 [1,0,4,0,7,0,8,0,6,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step42013 : Forces 13 101 9 [1,0,4,0,7,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step86873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86874⟩, True.intro⟩, step86875⟩, True.intro⟩, step86876⟩, True.intro⟩, step86877⟩, True.intro⟩, step86878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86879 : Forces 13 101 10 [1,0,4,0,7,0,0,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step86880 : Forces 13 101 10 [1,9,4,0,7,0,0,8,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step86881 : Forces 13 101 10 [1,0,4,9,7,0,0,8,6,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step148424 : Forces 13 101 11 [1,0,4,0,7,9,0,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step148425 : Forces 13 101 11 [1,10,4,0,7,9,0,8,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148426 : Forces 13 101 11 [1,0,4,10,7,9,0,8,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step226153 : Forces 13 101 12 [1,0,4,0,7,9,10,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226154 : Forces 13 101 12 [1,11,4,0,7,9,10,8,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step226155 : Forces 13 101 12 [1,0,4,11,7,9,10,8,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step226156 : Forces 13 101 12 [1,0,4,0,7,9,10,8,6,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step148427 : Forces 13 101 11 [1,0,4,0,7,9,10,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step226153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226154⟩, True.intro⟩, step226155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148428 : Forces 13 101 11 [1,0,4,0,7,9,0,8,6,10,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step86882 : Forces 13 101 10 [1,0,4,0,7,9,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step148424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148425⟩, True.intro⟩, step148426⟩, True.intro⟩, True.intro⟩, step148427⟩, True.intro⟩, True.intro⟩, step148428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148429 : Forces 13 101 11 [1,0,4,0,7,0,9,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148430 : Forces 13 101 11 [1,10,4,0,7,0,9,8,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148431 : Forces 13 101 11 [1,0,4,10,7,0,9,8,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step148432 : Forces 13 101 11 [1,0,4,0,7,10,9,8,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step148433 : Forces 13 101 11 [1,0,4,0,7,0,9,8,6,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86883 : Forces 13 101 10 [1,0,4,0,7,0,9,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step148429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148430⟩, True.intro⟩, step148431⟩, True.intro⟩, step148432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86884 : Forces 13 101 10 [1,0,4,0,7,0,0,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42014 : Forces 13 101 9 [1,0,4,0,7,0,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step86879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86880⟩, True.intro⟩, step86881⟩, True.intro⟩, step86882⟩, step86883⟩, True.intro⟩, True.intro⟩, step86884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42015 : Forces 13 101 9 [1,0,4,0,7,0,0,0,6,8,3,2] [] Required := by
  refine priced 10002 [(179,p 0xcaa78e628d1883162882),(357,p 0xaa678e628d18830e1882),(893,p 0xaa678e628b14830e1882),(357,p 0x9a278e628b14830e1882),(178,p 0x2689e318a14840e1882),(357,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step19060 : Forces 13 101 8 [1,0,4,0,7,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42010⟩, True.intro⟩, step42011⟩, True.intro⟩, step42012⟩, step42013⟩, step42014⟩, True.intro⟩, step42015⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
