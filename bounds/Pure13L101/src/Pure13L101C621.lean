import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30181 : Forces 13 101 9 [1,0,7,0,0,5,0,3,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step118008 : Forces 13 101 11 [1,8,7,0,0,5,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step188125 : Forces 13 101 12 [1,8,7,10,0,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step188126 : Forces 13 101 12 [1,8,7,10,11,5,0,3,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step188127 : Forces 13 101 12 [1,8,7,10,0,5,11,3,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step275931 : Forces 13 101 13 [1,8,7,10,0,5,0,3,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275932 : Forces 13 101 13 [1,8,7,10,12,5,0,3,11,0,2,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step275933 : Forces 13 101 13 [1,8,7,10,0,5,12,3,11,0,2,4] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step275934 : Forces 13 101 13 [1,8,7,10,0,5,0,3,11,12,2,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step188128 : Forces 13 101 12 [1,8,7,10,0,5,0,3,11,0,2,4] [] Required := by
  refine splitGap ?_ step275931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275932⟩, True.intro⟩, step275933⟩, True.intro⟩, True.intro⟩, step275934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188129 : Forces 13 101 12 [1,8,7,10,0,5,0,3,0,11,2,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step118009 : Forces 13 101 11 [1,8,7,10,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188126⟩, True.intro⟩, step188127⟩, True.intro⟩, step188128⟩, step188129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118010 : Forces 13 101 11 [1,8,7,0,10,5,0,3,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118011 : Forces 13 101 11 [1,8,7,0,0,5,10,3,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step118012 : Forces 13 101 11 [1,8,7,0,0,5,0,3,10,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a41324e62268c41852082902),(1,p 0x19314918a41324e62268c41842082102),(1,p 0x5a944483986922106)] ?_
  decide +kernel

theorem step118013 : Forces 13 101 11 [1,8,7,0,0,5,0,3,0,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step63949 : Forces 13 101 10 [1,8,7,0,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step118008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118009⟩, step118010⟩, True.intro⟩, step118011⟩, True.intro⟩, step118012⟩, step118013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30182 : Forces 13 101 9 [1,8,7,0,0,5,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63949
  decide +kernel

theorem step30183 : Forces 13 101 9 [1,0,7,8,0,5,0,3,0,0,2,4] [] Required := by
  refine priced 10003 [(290,p 0x32c98941324e622394818a3162882),(435,p 0x32c98941324e622314818a3122082),(145,p 0x32c98941320e622314818a3122082),(652,p 0x194c94a0890730d14a4122082),(72,p 0x194c94a0890730d14a40e1882)] ?_
  decide +kernel

theorem step63950 : Forces 13 101 10 [1,0,7,0,8,5,0,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step188130 : Forces 13 101 12 [1,9,7,0,8,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188131 : Forces 13 101 12 [1,9,7,11,8,5,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step188132 : Forces 13 101 12 [1,9,7,0,8,5,11,3,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step188133 : Forces 13 101 12 [1,9,7,0,8,5,0,3,11,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520992730939478c41852082902),(555,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step188134 : Forces 13 101 12 [1,9,7,0,8,5,0,3,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step118014 : Forces 13 101 11 [1,9,7,0,8,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188131⟩, True.intro⟩, True.intro⟩, step188132⟩, True.intro⟩, step188133⟩, step188134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63951 : Forces 13 101 10 [1,9,7,0,8,5,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118014
  decide +kernel

theorem step63952 : Forces 13 101 10 [1,0,7,9,8,5,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63953 : Forces 13 101 10 [1,0,7,0,8,5,9,3,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e2d261492911c831e3882),(278,p 0x1964c4a0524e252612928f1c831a3082),(324,p 0x32c92940d14830e1882),(1065,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step63954 : Forces 13 101 10 [1,0,7,0,8,5,0,3,9,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63955 : Forces 13 101 10 [1,0,7,0,8,5,0,3,0,9,2,4] [] Required := by
  refine priced 50 [(5,p 0xc98941320e610728d1883122082),(1,p 0x4c94a0890730b10830e1882),(2,p 0x94a4890730b10830e1882),(1,p 0x25292239cc10840e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step30184 : Forces 13 101 9 [1,0,7,0,8,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63951⟩, True.intro⟩, step63952⟩, True.intro⟩, True.intro⟩, step63953⟩, True.intro⟩, step63954⟩, step63955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30185 : Forces 13 101 9 [1,0,7,0,0,5,8,3,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step30186 : Forces 13 101 9 [1,0,7,0,0,5,0,3,8,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d1883122082)] ?_
  decide +kernel

theorem step30187 : Forces 13 101 9 [1,0,7,0,0,5,0,3,0,8,2,4] [] Required := by
  refine priced 10001 [(1000,p 0x1931282641cc44d1883122082),(667,p 0x25292241cc34910830e1882),(333,p 0x94a439ce34910830e1882)] ?_
  decide +kernel

theorem step13895 : Forces 13 101 8 [1,0,7,0,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step30181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30182⟩, True.intro⟩, step30183⟩, step30184⟩, True.intro⟩, step30185⟩, True.intro⟩, step30186⟩, step30187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30188 : Forces 13 101 9 [1,0,0,7,0,5,0,3,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step118015 : Forces 13 101 11 [1,8,0,7,0,5,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step188135 : Forces 13 101 12 [1,8,10,7,0,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step188136 : Forces 13 101 12 [1,8,10,7,11,5,0,3,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step188137 : Forces 13 101 12 [1,8,10,7,0,5,11,3,0,0,2,4] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step275935 : Forces 13 101 13 [1,8,10,7,0,5,0,3,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275936 : Forces 13 101 13 [1,8,10,7,12,5,0,3,11,0,2,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step275937 : Forces 13 101 13 [1,8,10,7,0,5,12,3,11,0,2,4] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step275938 : Forces 13 101 13 [1,8,10,7,0,5,0,3,11,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step188138 : Forces 13 101 12 [1,8,10,7,0,5,0,3,11,0,2,4] [] Required := by
  refine splitGap ?_ step275935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275936⟩, True.intro⟩, step275937⟩, True.intro⟩, True.intro⟩, step275938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188139 : Forces 13 101 12 [1,8,10,7,0,5,0,3,0,11,2,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step118016 : Forces 13 101 11 [1,8,10,7,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188136⟩, True.intro⟩, step188137⟩, True.intro⟩, step188138⟩, step188139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118017 : Forces 13 101 11 [1,8,0,7,10,5,0,3,0,0,2,4] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0a92730839441c834618830c2),(192,p 0x1964c4a0992730839441c834618830c2),(385,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step188140 : Forces 13 101 12 [1,8,0,7,0,5,10,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step188141 : Forces 13 101 12 [1,8,11,7,0,5,10,3,0,0,2,4] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step188142 : Forces 13 101 12 [1,8,0,7,11,5,10,3,0,0,2,4] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step188143 : Forces 13 101 12 [1,8,0,7,0,5,10,3,11,0,2,4] [] Required := by
  refine priced 5000 [(128,p 0xc98a48c520628e314626494844618830c2),(385,p 0x3262922d482231482c418820c2)] ?_
  decide +kernel

theorem step188144 : Forces 13 101 12 [1,8,0,7,0,5,10,3,0,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step118018 : Forces 13 101 11 [1,8,0,7,0,5,10,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188141⟩, True.intro⟩, step188142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188143⟩, step188144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118019 : Forces 13 101 11 [1,8,0,7,0,5,0,3,10,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394834418820c2)] ?_
  decide +kernel

theorem step188145 : Forces 13 101 12 [1,8,0,7,0,5,0,3,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step361472 : Forces 13 101 14 [1,8,11,7,0,5,0,3,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step361473 : Forces 13 101 14 [1,8,11,7,13,5,0,3,0,10,2,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step361474 : Forces 13 101 14 [1,8,11,7,0,5,13,3,0,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step361475 : Forces 13 101 14 [1,8,11,7,0,5,0,3,13,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step275939 : Forces 13 101 13 [1,8,11,7,0,5,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step361472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361473⟩, True.intro⟩, step361474⟩, True.intro⟩, step361475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188146 : Forces 13 101 12 [1,8,11,7,0,5,0,3,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275939
  decide +kernel

theorem step188147 : Forces 13 101 12 [1,8,0,7,11,5,0,3,0,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step188148 : Forces 13 101 12 [1,8,0,7,0,5,11,3,0,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step188149 : Forces 13 101 12 [1,8,0,7,0,5,0,3,11,10,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step118020 : Forces 13 101 11 [1,8,0,7,0,5,0,3,0,10,2,4] [] Required := by
  refine splitGap ?_ step188145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step188146⟩, True.intro⟩, step188147⟩, True.intro⟩, step188148⟩, True.intro⟩, step188149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63956 : Forces 13 101 10 [1,8,0,7,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step118015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118016⟩, True.intro⟩, step118017⟩, True.intro⟩, step118018⟩, True.intro⟩, step118019⟩, step118020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30189 : Forces 13 101 9 [1,8,0,7,0,5,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63956
  decide +kernel

theorem step63957 : Forces 13 101 10 [1,0,8,7,0,5,0,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step63958 : Forces 13 101 10 [1,9,8,7,0,5,0,3,0,0,2,4] [] Required := by
  refine priced 10000 [(417,p 0x1964c4a0992731118a40c51852882942),(416,p 0x65931282649cc4462903146),(834,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step63959 : Forces 13 101 10 [1,0,8,7,9,5,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63960 : Forces 13 101 10 [1,0,8,7,0,5,9,3,0,0,2,4] [] Required := by
  refine priced 10007 [(455,p 0x1964c4a0624e312626414820a31a3082),(454,p 0x32a92940d14a40e1882),(455,p 0xca64a5018a50e1882)] ?_
  decide +kernel

theorem step63961 : Forces 13 101 10 [1,0,8,7,0,5,0,3,9,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e622314818a3122082)] ?_
  decide +kernel

theorem step63962 : Forces 13 101 10 [1,0,8,7,0,5,0,3,0,9,2,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step30190 : Forces 13 101 9 [1,0,8,7,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63958⟩, True.intro⟩, True.intro⟩, step63959⟩, True.intro⟩, step63960⟩, True.intro⟩, step63961⟩, step63962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30191 : Forces 13 101 9 [1,0,0,7,8,5,0,3,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step30192 : Forces 13 101 9 [1,0,0,7,0,5,8,3,0,0,2,4] [] Required := by
  refine priced 9998 [(397,p 0x32c98940c49c624c4c829079a3082),(133,p 0x32c96940949c4a4c3c62904922082),(993,p 0xca64a5034529048e1882),(66,p 0x94a438a1082)] ?_
  decide +kernel

theorem step30193 : Forces 13 101 9 [1,0,0,7,0,5,0,3,8,0,2,4] [] Required := by
  refine priced 33 [(1,p 0x32629231482649cc4472906962882),(1,p 0x3262922d482649cc3c72906922082),(2,p 0x3262922d482649cc3c72905922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step63963 : Forces 13 101 10 [1,0,0,7,0,5,0,3,0,8,2,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step63964 : Forces 13 101 10 [1,9,0,7,0,5,0,3,0,8,2,4] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step63965 : Forces 13 101 10 [1,0,9,7,0,5,0,3,0,8,2,4] [] Required := by
  refine priced 10000 [(909,p 0xc98941320e622314818a3122082),(909,p 0x4c94a0890730d14a40e1882),(455,p 0xa1082)] ?_
  decide +kernel

theorem step63966 : Forces 13 101 10 [1,0,0,7,9,5,0,3,0,8,2,4] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step63967 : Forces 13 101 10 [1,0,0,7,0,5,9,3,0,8,2,4] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step63968 : Forces 13 101 10 [1,0,0,7,0,5,0,3,9,8,2,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30194 : Forces 13 101 9 [1,0,0,7,0,5,0,3,0,8,2,4] [] Required := by
  refine splitGap ?_ step63963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63964⟩, step63965⟩, True.intro⟩, step63966⟩, True.intro⟩, step63967⟩, True.intro⟩, step63968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13896 : Forces 13 101 8 [1,0,0,7,0,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step30188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30189⟩, step30190⟩, True.intro⟩, step30191⟩, True.intro⟩, step30192⟩, True.intro⟩, step30193⟩, step30194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30195 : Forces 13 101 9 [1,0,0,0,7,5,0,3,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step118021 : Forces 13 101 11 [1,8,0,0,7,5,0,3,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step188150 : Forces 13 101 12 [1,8,10,0,7,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188151 : Forces 13 101 12 [1,8,10,11,7,5,0,3,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step188152 : Forces 13 101 12 [1,8,10,0,7,5,11,3,0,0,2,4] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step188153 : Forces 13 101 12 [1,8,10,0,7,5,0,3,11,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520992730939478c41852082902),(555,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step410158 : Forces 13 101 15 [1,8,10,0,7,5,0,3,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step434840 : Forces 13 101 16 [1,8,10,14,7,5,0,3,0,11,2,4] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434841 : Forces 13 101 16 [1,8,10,14,7,5,15,3,0,11,2,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step434842 : Forces 13 101 16 [1,8,10,14,7,5,0,3,15,11,2,4] [] Required := by
  refine collision 1 4 8 12 32 ?_
  decide +kernel

theorem step410159 : Forces 13 101 15 [1,8,10,14,7,5,0,3,0,11,2,4] [] Required := by
  refine splitGap ?_ step434840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434841⟩, True.intro⟩, step434842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410160 : Forces 13 101 15 [1,8,10,0,7,5,14,3,0,11,2,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step410161 : Forces 13 101 15 [1,8,10,0,7,5,0,3,14,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step361476 : Forces 13 101 14 [1,8,10,0,7,5,0,3,0,11,2,4] [] Required := by
  refine splitGap ?_ step410158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410159⟩, True.intro⟩, True.intro⟩, step410160⟩, True.intro⟩, step410161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275940 : Forces 13 101 13 [1,8,10,0,7,5,0,3,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361476
  decide +kernel

theorem step188154 : Forces 13 101 12 [1,8,10,0,7,5,0,3,0,11,2,4] [] Required := by
  refine advance 4 6 ?_ step275940
  decide +kernel

theorem step118022 : Forces 13 101 11 [1,8,10,0,7,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188151⟩, True.intro⟩, True.intro⟩, step188152⟩, True.intro⟩, step188153⟩, step188154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118023 : Forces 13 101 11 [1,8,0,10,7,5,0,3,0,0,2,4] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0a92730839441c834618830c2),(192,p 0x1964c4a0992730839441c834618830c2),(385,p 0x1964c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step118024 : Forces 13 101 11 [1,8,0,0,7,5,10,3,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step118025 : Forces 13 101 11 [1,8,0,0,7,5,0,3,10,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e612728f34518828c2),(555,p 0x19314918a41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step118026 : Forces 13 101 11 [1,8,0,0,7,5,0,3,0,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63969 : Forces 13 101 10 [1,8,0,0,7,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step118021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118022⟩, step118023⟩, True.intro⟩, True.intro⟩, step118024⟩, True.intro⟩, step118025⟩, step118026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30196 : Forces 13 101 9 [1,8,0,0,7,5,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63969
  decide +kernel

theorem step63970 : Forces 13 101 10 [1,0,8,0,7,5,0,3,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step188155 : Forces 13 101 12 [1,9,8,0,7,5,0,3,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188156 : Forces 13 101 12 [1,9,8,11,7,5,0,3,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step188157 : Forces 13 101 12 [1,9,8,0,7,5,11,3,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step188158 : Forces 13 101 12 [1,9,8,0,7,5,0,3,11,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520992730939478c41852082902),(555,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step188159 : Forces 13 101 12 [1,9,8,0,7,5,0,3,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step118027 : Forces 13 101 11 [1,9,8,0,7,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step188155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188156⟩, True.intro⟩, True.intro⟩, step188157⟩, True.intro⟩, step188158⟩, step188159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63971 : Forces 13 101 10 [1,9,8,0,7,5,0,3,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118027
  decide +kernel

theorem step63972 : Forces 13 101 10 [1,0,8,9,7,5,0,3,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63973 : Forces 13 101 10 [1,0,8,0,7,5,9,3,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step63974 : Forces 13 101 10 [1,0,8,0,7,5,0,3,9,0,2,4] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step63975 : Forces 13 101 10 [1,0,8,0,7,5,0,3,0,9,2,4] [] Required := by
  refine priced 50 [(5,p 0xc98941320e610728d1883122082),(1,p 0x4c94a0890730b10830e1882),(2,p 0x94a4890730b10830e1882),(1,p 0x25292239cc10840e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step30197 : Forces 13 101 9 [1,0,8,0,7,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step63970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63971⟩, True.intro⟩, step63972⟩, True.intro⟩, True.intro⟩, step63973⟩, True.intro⟩, step63974⟩, step63975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30198 : Forces 13 101 9 [1,0,0,8,7,5,0,3,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step30199 : Forces 13 101 9 [1,0,0,0,7,5,8,3,0,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30200 : Forces 13 101 9 [1,0,0,0,7,5,0,3,8,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x32629231482e49cc24e5226962882),(638,p 0x32629231482649cc24e51a6962882),(213,p 0x32629231482641cc20e51a58e1882),(425,p 0x38a1082)] ?_
  decide +kernel

theorem step30201 : Forces 13 101 9 [1,0,0,0,7,5,0,3,0,8,2,4] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e51a6922082),(1111,p 0x20e71238a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step13897 : Forces 13 101 8 [1,0,0,0,7,5,0,3,0,0,2,4] [] Required := by
  refine splitGap ?_ step30195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30196⟩, step30197⟩, step30198⟩, True.intro⟩, True.intro⟩, step30199⟩, True.intro⟩, step30200⟩, step30201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13898 : Forces 13 101 8 [1,0,0,0,0,5,7,3,0,0,2,4] [] Required := by
  refine priced 10002 [(34,p 0x659312818938c498ba679a3082),(444,p 0x659312818938c4989a679a3082),(34,p 0x659312818938c4989a24922082),(751,p 0x6494a469248e1882),(580,p 0x1238a1082)] ?_
  decide +kernel

theorem step13899 : Forces 13 101 8 [1,0,0,0,0,5,0,3,7,0,2,4] [] Required := by
  refine priced 10001 [(278,p 0x64c52462904c93989a269a3082),(833,p 0x64c52462904c939889a5922082),(278,p 0x1ce71238a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step13900 : Forces 13 101 8 [1,0,0,0,0,5,0,3,0,7,2,4] [] Required := by
  refine priced 10000 [(556,p 0x3262504c839889a6922082),(555,p 0x3262504c839889a5922082),(556,p 0x839c59238a1082),(1111,p 0x739c59238a1082)] ?_
  decide +kernel

theorem step2731 : Forces 13 101 6 [1,0,0,0,0,0,5,3,0,0,2,4] [] Required := by
  refine priced 10000 [(506,p 0xcb262503127268a26962882),(1013,p 0xca64a5025272269648e1882),(127,p 0xca64a5025272259648e1882),(253,p 0xb52859238a1082),(126,p 0x59238a1082),(127,p 0xb10840a1082),(126,p 0x14a50a1082),(64,p 0xa1082)] ?_
  decide +kernel

theorem step2732 : Forces 13 101 6 [1,0,0,0,0,0,0,3,5,0,2,4] [] Required := by
  refine priced 10002 [(244,p 0xc98a48c520ba699a6962882),(271,p 0xc98a48c5209a699a6962882),(244,p 0xc98a48c5209a689a5962882),(298,p 0xc98a48c5209a689a5922082),(54,p 0x99a59238e1882),(136,p 0xf18c61238e1882),(244,p 0x1e318c10840a1082),(81,p 0x318c10840a1082),(54,p 0x10840a1082)] ?_
  decide +kernel

theorem step2733 : Forces 13 101 6 [1,0,0,0,0,0,0,3,0,5,2,4] [] Required := by
  refine priced 10000 [(119,p 0x64c4a0aa28a26962882),(952,p 0x64c4a09a289a5922082),(239,p 0x94a48a269648e1882),(1190,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step888 : Forces 13 101 5 [1,0,0,0,0,0,0,0,3,0,2,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c5993149329a689e5962882),(1,p 0xc98c5993149269a279a4922082),(1,p 0x326316314a2689e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

end Pure13L101
