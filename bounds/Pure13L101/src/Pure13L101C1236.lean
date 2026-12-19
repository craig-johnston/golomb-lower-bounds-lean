import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7679 : Forces 13 101 7 [1,0,0,5,0,3,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step37169 : Forces 13 101 9 [1,6,0,5,0,3,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37170 : Forces 13 101 9 [1,6,8,5,0,3,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step37171 : Forces 13 101 9 [1,6,0,5,8,3,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(270,p 0x65964c4a0a94730939441c83c618830c2),(271,p 0x65964c4a0a94730939441c834618830c2),(270,p 0x65964a4a0992730839441c834618830c2),(2027,p 0x325294)] ?_
  decide +kernel

theorem step37172 : Forces 13 101 9 [1,6,0,5,0,3,8,4,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(417,p 0x65954a4a04a4e25261e314824418820c2),(417,p 0x32caa4a5025271e314824418820c2),(1250,p 0x325294)] ?_
  decide +kernel

theorem step37173 : Forces 13 101 9 [1,6,0,5,0,3,0,4,8,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x659314918a41528e626414834618830c2),(143,p 0x659314918a41524e622394834618830c2),(71,p 0x659314918a41324e61e314834418820c2),(572,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step78398 : Forces 13 101 10 [1,6,0,5,0,3,0,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78399 : Forces 13 101 10 [1,6,9,5,0,3,0,4,0,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78400 : Forces 13 101 10 [1,6,0,5,9,3,0,4,0,8,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78401 : Forces 13 101 10 [1,6,0,5,0,3,9,4,0,8,0,2] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a0524e292622414834518828c2),(909,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step78402 : Forces 13 101 10 [1,6,0,5,0,3,0,4,9,8,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138731 : Forces 13 101 11 [1,6,0,5,0,3,0,4,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138732 : Forces 13 101 11 [1,6,10,5,0,3,0,4,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step138733 : Forces 13 101 11 [1,6,0,5,10,3,0,4,0,8,9,2] [] Required := by
  refine priced 9998 [(625,p 0x64c4a0a94730939441c834618830c2),(208,p 0x64a4a0990730839441c834618830c2),(417,p 0x4a52)] ?_
  decide +kernel

theorem step138734 : Forces 13 101 11 [1,6,0,5,0,3,10,4,0,8,9,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step138735 : Forces 13 101 11 [1,6,0,5,0,3,0,4,10,8,9,2] [] Required := by
  refine priced 10004 [(385,p 0x1528e622414834618830c2),(769,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step78403 : Forces 13 101 10 [1,6,0,5,0,3,0,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step138731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138732⟩, True.intro⟩, step138733⟩, True.intro⟩, step138734⟩, True.intro⟩, step138735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37174 : Forces 13 101 9 [1,6,0,5,0,3,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step78398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78399⟩, True.intro⟩, step78400⟩, True.intro⟩, step78401⟩, True.intro⟩, step78402⟩, True.intro⟩, step78403⟩, True.intro⟩
  decide +kernel

theorem step78404 : Forces 13 101 10 [1,6,0,5,0,3,0,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78405 : Forces 13 101 10 [1,6,9,5,0,3,0,4,0,0,8,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0a9273111ca40c51862883142),(1072,p 0x32a94941120e61a3148),(535,p 0xba64a50448398314a),(715,p 0x4a52)] ?_
  decide +kernel

theorem step78406 : Forces 13 101 10 [1,6,0,5,9,3,0,4,0,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0a94730939441c83c618830c2),(1,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x2a4a52),(3,p 0x5294)] ?_
  decide +kernel

theorem step215850 : Forces 13 101 12 [1,6,0,5,0,3,9,4,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step215851 : Forces 13 101 12 [1,6,11,5,0,3,9,4,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 16 ?_
  decide +kernel

theorem step215852 : Forces 13 101 12 [1,6,0,5,11,3,9,4,0,0,8,2] [] Required := by
  refine collision 3 5 5 8 16 ?_
  decide +kernel

theorem step215853 : Forces 13 101 12 [1,6,0,5,0,3,9,4,11,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822314824418820c2),(834,p 0x325292294822314824418820c2)] ?_
  decide +kernel

theorem step420291 : Forces 13 101 15 [1,6,0,5,0,3,9,4,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420292 : Forces 13 101 15 [1,6,14,5,0,3,9,4,0,11,8,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step420293 : Forces 13 101 15 [1,6,0,5,14,3,9,4,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step420294 : Forces 13 101 15 [1,6,0,5,0,3,9,4,14,11,8,2] [] Required := by
  refine priced 8 [(1,p 0x2239482c418820c2)] ?_
  decide +kernel

theorem step380780 : Forces 13 101 14 [1,6,0,5,0,3,9,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step420291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420292⟩, True.intro⟩, step420293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308684 : Forces 13 101 13 [1,6,0,5,0,3,9,4,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step380780
  decide +kernel

theorem step215854 : Forces 13 101 12 [1,6,0,5,0,3,9,4,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step308684
  decide +kernel

theorem step138736 : Forces 13 101 11 [1,6,0,5,0,3,9,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step215850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215851⟩, True.intro⟩, step215852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215853⟩, step215854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78407 : Forces 13 101 10 [1,6,0,5,0,3,9,4,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138736
  decide +kernel

theorem step215855 : Forces 13 101 12 [1,6,0,5,0,3,0,4,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215856 : Forces 13 101 12 [1,6,11,5,0,3,0,4,9,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x19294914a41324e61a3148),(690,p 0x19294914a41120e61a3148)] ?_
  decide +kernel

theorem step215857 : Forces 13 101 12 [1,6,0,5,11,3,0,4,9,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a94730939441c834618830c2),(769,p 0xa52818c6),(770,p 0x5294)] ?_
  decide +kernel

theorem step215858 : Forces 13 101 12 [1,6,0,5,0,3,11,4,9,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822314824418820c2),(834,p 0x325292294822314824418820c2)] ?_
  decide +kernel

theorem step215859 : Forces 13 101 12 [1,6,0,5,0,3,0,4,9,11,8,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step138737 : Forces 13 101 11 [1,6,0,5,0,3,0,4,9,0,8,2] [] Required := by
  refine splitGap ?_ step215855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215856⟩, True.intro⟩, step215857⟩, True.intro⟩, step215858⟩, True.intro⟩, True.intro⟩, step215859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78408 : Forces 13 101 10 [1,6,0,5,0,3,0,4,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138737
  decide +kernel

theorem step215860 : Forces 13 101 12 [1,6,0,5,0,3,0,4,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215861 : Forces 13 101 12 [1,6,11,5,0,3,0,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step215862 : Forces 13 101 12 [1,6,0,5,11,3,0,4,0,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step308685 : Forces 13 101 13 [1,6,0,5,0,3,11,4,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308686 : Forces 13 101 13 [1,6,12,5,0,3,11,4,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step308687 : Forces 13 101 13 [1,6,0,5,12,3,11,4,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step308688 : Forces 13 101 13 [1,6,0,5,0,3,11,4,12,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step215863 : Forces 13 101 12 [1,6,0,5,0,3,11,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step308685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308686⟩, True.intro⟩, step308687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215864 : Forces 13 101 12 [1,6,0,5,0,3,0,4,11,9,8,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step138738 : Forces 13 101 11 [1,6,0,5,0,3,0,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step215860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215861⟩, True.intro⟩, step215862⟩, True.intro⟩, step215863⟩, True.intro⟩, step215864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78409 : Forces 13 101 10 [1,6,0,5,0,3,0,4,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step138738
  decide +kernel

theorem step37175 : Forces 13 101 9 [1,6,0,5,0,3,0,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step78404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78405⟩, True.intro⟩, step78406⟩, True.intro⟩, step78407⟩, True.intro⟩, step78408⟩, step78409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16660 : Forces 13 101 8 [1,6,0,5,0,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step37169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37170⟩, True.intro⟩, step37171⟩, True.intro⟩, step37172⟩, True.intro⟩, step37173⟩, step37174⟩, step37175⟩, True.intro⟩
  decide +kernel

theorem step7680 : Forces 13 101 7 [1,6,0,5,0,3,0,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16660
  decide +kernel

theorem step7681 : Forces 13 101 7 [1,0,6,5,0,3,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step7682 : Forces 13 101 7 [1,0,0,5,6,3,0,4,0,0,0,2] [] Required := by
  refine priced 5000 [(17,p 0xcb2c98941930e614728a39089e3882),(394,p 0xcb2c98941524e610728839069a3082),(257,p 0x3262941ce70a1082)] ?_
  decide +kernel

theorem step7683 : Forces 13 101 7 [1,0,0,5,0,3,6,4,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7684 : Forces 13 101 7 [1,0,0,5,0,3,0,4,6,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4c829069a3082),(571,p 0xcb2629231482649cc3c72906922082),(286,p 0xcb25a9229482649cc3462904922082),(857,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16661 : Forces 13 101 8 [1,0,0,5,0,3,0,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step78410 : Forces 13 101 10 [1,7,0,5,0,3,0,4,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78411 : Forces 13 101 10 [1,7,9,5,0,3,0,4,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78412 : Forces 13 101 10 [1,7,0,5,9,3,0,4,0,6,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78413 : Forces 13 101 10 [1,7,0,5,0,3,9,4,0,6,0,2] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a0524e292622414834518828c2),(909,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step78414 : Forces 13 101 10 [1,7,0,5,0,3,0,4,9,6,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138739 : Forces 13 101 11 [1,7,0,5,0,3,0,4,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138740 : Forces 13 101 11 [1,7,10,5,0,3,0,4,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step138741 : Forces 13 101 11 [1,7,0,5,10,3,0,4,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step138742 : Forces 13 101 11 [1,7,0,5,0,3,10,4,0,6,9,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step138743 : Forces 13 101 11 [1,7,0,5,0,3,0,4,10,6,9,2] [] Required := by
  refine priced 10000 [(769,p 0x1320e61e394824418820c2),(385,p 0x1120e61e394824418820c2),(384,p 0x111ce61a314824418820c2),(385,p 0x2239cc34629020c6)] ?_
  decide +kernel

theorem step78415 : Forces 13 101 10 [1,7,0,5,0,3,0,4,0,6,9,2] [] Required := by
  refine splitGap ?_ step138739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138740⟩, True.intro⟩, step138741⟩, True.intro⟩, step138742⟩, True.intro⟩, step138743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37176 : Forces 13 101 9 [1,7,0,5,0,3,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step78410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78411⟩, True.intro⟩, step78412⟩, True.intro⟩, step78413⟩, True.intro⟩, step78414⟩, True.intro⟩, step78415⟩, True.intro⟩
  decide +kernel

theorem step16662 : Forces 13 101 8 [1,7,0,5,0,3,0,4,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step37176
  decide +kernel

theorem step16663 : Forces 13 101 8 [1,0,7,5,0,3,0,4,0,6,0,2] [] Required := by
  refine priced 10002 [(476,p 0x64c5a8c98941528e622394818a3122082),(147,p 0x64c5a8c96941120e61a314818a3122082),(128,p 0x64c5a8a94941120e61a314814a3122082),(787,p 0x64c5a8a92941120e61a314814a3122082),(129,p 0xc98b51525282241cc18a5122082)] ?_
  decide +kernel

theorem step16664 : Forces 13 101 8 [1,0,0,5,7,3,0,4,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16665 : Forces 13 101 8 [1,0,0,5,0,3,7,4,0,6,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step16666 : Forces 13 101 8 [1,0,0,5,0,3,0,4,7,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step37177 : Forces 13 101 9 [1,0,0,5,0,3,0,4,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step37178 : Forces 13 101 9 [1,8,0,5,0,3,0,4,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37179 : Forces 13 101 9 [1,0,8,5,0,3,0,4,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step37180 : Forces 13 101 9 [1,0,0,5,8,3,0,4,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step37181 : Forces 13 101 9 [1,0,0,5,0,3,8,4,0,6,7,2] [] Required := by
  refine collision 5 8 9 12 15 ?_
  decide +kernel

theorem step37182 : Forces 13 101 9 [1,0,0,5,0,3,0,4,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step16667 : Forces 13 101 8 [1,0,0,5,0,3,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step37177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37178⟩, step37179⟩, True.intro⟩, step37180⟩, True.intro⟩, step37181⟩, True.intro⟩, step37182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7685 : Forces 13 101 7 [1,0,0,5,0,3,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step16661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16662⟩, step16663⟩, True.intro⟩, step16664⟩, True.intro⟩, step16665⟩, True.intro⟩, step16666⟩, True.intro⟩, step16667⟩, True.intro⟩
  decide +kernel

theorem step16668 : Forces 13 101 8 [1,0,0,5,0,3,0,4,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step16669 : Forces 13 101 8 [1,7,0,5,0,3,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16670 : Forces 13 101 8 [1,0,7,5,0,3,0,4,0,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x32c96941324e622314818a3122082),(834,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step16671 : Forces 13 101 8 [1,0,0,5,7,3,0,4,0,0,6,2] [] Required := by
  refine priced 9999 [(112,p 0x32c98941924e61272883906962882),(113,p 0x32c98941920e61072883906962882),(674,p 0x32c98941320e61072883906962882),(112,p 0x1964c4a099073083945962882),(225,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step16672 : Forces 13 101 8 [1,0,0,5,0,3,7,4,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x32c98940c49c624c4c829089a3082),(652,p 0x195494a04a4e3462904922082),(870,p 0x294a0a1082)] ?_
  decide +kernel

theorem step16673 : Forces 13 101 8 [1,0,0,5,0,3,0,4,7,0,6,2] [] Required := by
  refine priced 10001 [(223,p 0x32629231482e51cc4c929079a3082),(179,p 0x32629231482a49cc4c829069a3082),(669,p 0x3262922d482649cc3462905922082),(45,p 0x1929492649cc3462904922082),(848,p 0xa1082)] ?_
  decide +kernel

theorem step78416 : Forces 13 101 10 [1,0,0,5,0,3,0,4,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step215865 : Forces 13 101 12 [1,9,0,5,0,3,0,4,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215866 : Forces 13 101 12 [1,9,11,5,0,3,0,4,0,7,6,2] [] Required := by
  refine priced 10000 [(238,p 0x1931282649cc3462903146),(238,p 0xc98941120e61a3148),(1905,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step215867 : Forces 13 101 12 [1,9,0,5,11,3,0,4,0,7,6,2] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0a94730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step215868 : Forces 13 101 12 [1,9,0,5,0,3,11,4,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step215869 : Forces 13 101 12 [1,9,0,5,0,3,0,4,11,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step138744 : Forces 13 101 11 [1,9,0,5,0,3,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step215865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215866⟩, True.intro⟩, step215867⟩, True.intro⟩, step215868⟩, True.intro⟩, step215869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78417 : Forces 13 101 10 [1,9,0,5,0,3,0,4,0,7,6,2] [] Required := by
  refine advance 0 2 ?_ step138744
  decide +kernel

theorem step78418 : Forces 13 101 10 [1,0,9,5,0,3,0,4,0,7,6,2] [] Required := by
  refine priced 10003 [(667,p 0xc98941324e622394818a3122082),(166,p 0x5ca4a0890730d18a4122082),(834,p 0x5494a0890730d18a4122082)] ?_
  decide +kernel

theorem step78419 : Forces 13 101 10 [1,0,0,5,9,3,0,4,0,7,6,2] [] Required := by
  refine priced 5001 [(185,p 0xc98941524e612728839069a3082),(93,p 0xc98941524e61272883906962882),(185,p 0xc98941320e61072883906962882)] ?_
  decide +kernel

theorem step78420 : Forces 13 101 10 [1,0,0,5,0,3,9,4,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step78421 : Forces 13 101 10 [1,0,0,5,0,3,0,4,9,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step37183 : Forces 13 101 9 [1,0,0,5,0,3,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step78416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78417⟩, step78418⟩, True.intro⟩, step78419⟩, True.intro⟩, step78420⟩, True.intro⟩, step78421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16674 : Forces 13 101 8 [1,0,0,5,0,3,0,4,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step37183
  decide +kernel

theorem step7686 : Forces 13 101 7 [1,0,0,5,0,3,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step16668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16669⟩, step16670⟩, True.intro⟩, step16671⟩, True.intro⟩, step16672⟩, True.intro⟩, step16673⟩, step16674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3019 : Forces 13 101 6 [1,0,0,5,0,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7680⟩, step7681⟩, True.intro⟩, step7682⟩, True.intro⟩, step7683⟩, True.intro⟩, step7684⟩, step7685⟩, step7686⟩, True.intro⟩
  decide +kernel

theorem step7687 : Forces 13 101 7 [1,0,0,0,5,3,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc20e51e5962882),(1,p 0x1965925282641cc1ce51a4922082),(1,p 0xcb299294111ce61638e1882)] ?_
  decide +kernel

theorem step7688 : Forces 13 101 7 [1,6,0,0,5,3,0,4,0,0,0,2] [] Required := by
  refine priced 9998 [(357,p 0xcb2c98941928e614729134618830c2),(357,p 0xcb2c98941524e612729134618830c2),(1429,p 0x64a52818c6),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step7689 : Forces 13 101 7 [1,0,6,0,5,3,0,4,0,0,0,2] [] Required := by
  refine priced 80 [(1,p 0xcb2c9894192ce614729120831a3082),(4,p 0xcb2c98941528e612729118831a3082),(1,p 0xcb2c98941324e612728d1883122082),(12,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7690 : Forces 13 101 7 [1,0,0,6,5,3,0,4,0,0,0,2] [] Required := by
  refine priced 5000 [(17,p 0xcb2c98941930e614728a39089e3882),(394,p 0xcb2c98941524e610728839069a3082),(257,p 0x3262941ce70a1082)] ?_
  decide +kernel

theorem step7691 : Forces 13 101 7 [1,0,0,0,5,3,6,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25261e5962882),(1,p 0x32cb24a5025271a4922082),(1,p 0x1965325281638e1882)] ?_
  decide +kernel

theorem step7692 : Forces 13 101 7 [1,0,0,0,5,3,0,4,6,0,0,2] [] Required := by
  refine priced 5000 [(357,p 0xcb2629231482a49cc24e51a69a3082),(143,p 0xcb2629231482a49cc24e51a58e1882)] ?_
  decide +kernel

theorem step7693 : Forces 13 101 7 [1,0,0,0,5,3,0,4,0,6,0,2] [] Required := by
  refine priced 10004 [(556,p 0xc98b51931282a49cc24e52269a3082),(555,p 0xc98b51929282241cc20e51a48e1882),(1111,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7694 : Forces 13 101 7 [1,0,0,0,5,3,0,4,0,0,6,2] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step3020 : Forces 13 101 6 [1,0,0,0,5,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7688⟩, step7689⟩, step7690⟩, True.intro⟩, True.intro⟩, step7691⟩, True.intro⟩, step7692⟩, step7693⟩, step7694⟩, True.intro⟩
  decide +kernel

theorem step3021 : Forces 13 101 6 [1,0,0,0,0,3,5,4,0,0,0,2] [] Required := by
  refine priced 10003 [(309,p 0x19659312818938c4989a689e3882),(26,p 0x19659312818938c4988a27922082),(259,p 0x19655292814938a49889a4922082),(159,p 0x6594c94a069648e1882),(502,p 0x6594c94a069638e1882),(159,p 0x1965325281238e1882),(181,p 0x65925291238a1082),(130,p 0x65525291238a1082),(29,p 0x19294a1238a1082),(312,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step3022 : Forces 13 101 6 [1,0,0,0,0,3,0,4,5,0,0,2] [] Required := by
  refine priced 10002 [(128,p 0x1964c524629054939899a69a3082),(769,p 0x1964c52462904c939899a6922082),(129,p 0x1964c52462904c939889a5922082),(128,p 0x1964a52452904c939869a4922082),(641,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step7695 : Forces 13 101 7 [1,0,0,0,0,3,0,4,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939889e5962882),(1,p 0x19316a324a504c839879a4922082),(1,p 0x19316a264a5044739869638e1882)] ?_
  decide +kernel

end Pure13L101
