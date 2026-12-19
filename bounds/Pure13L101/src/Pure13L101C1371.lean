import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8138 : Forces 13 101 7 [1,0,0,4,0,5,0,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step39159 : Forces 13 101 9 [1,6,0,4,0,5,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step39160 : Forces 13 101 9 [1,6,8,4,0,5,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step39161 : Forces 13 101 9 [1,6,0,4,8,5,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step39162 : Forces 13 101 9 [1,6,0,4,0,5,8,3,0,0,0,2] [] Required := by
  refine priced 10005 [(455,p 0x65964c4a0524e292622414834518828c2),(909,p 0x32caa525025271e314824418820c2),(454,p 0x325294)] ?_
  decide +kernel

theorem step39163 : Forces 13 101 9 [1,6,0,4,0,5,0,3,8,0,0,2] [] Required := by
  refine priced 10000 [(571,p 0x659314918a41524e622394834518828c2),(286,p 0x659314918a41524e62231482c518828c2),(286,p 0x659294914a41324e61a314824418820c2),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step81829 : Forces 13 101 10 [1,6,0,4,0,5,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81830 : Forces 13 101 10 [1,6,9,4,0,5,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step81831 : Forces 13 101 10 [1,6,0,4,9,5,0,3,0,8,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81832 : Forces 13 101 10 [1,6,0,4,0,5,9,3,0,8,0,2] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a0524e292622414834518828c2),(909,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step81833 : Forces 13 101 10 [1,6,0,4,0,5,0,3,9,8,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142644 : Forces 13 101 11 [1,6,0,4,0,5,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142645 : Forces 13 101 11 [1,6,10,4,0,5,0,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step142646 : Forces 13 101 11 [1,6,0,4,10,5,0,3,0,8,9,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step314031 : Forces 13 101 13 [1,6,0,4,0,5,10,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314032 : Forces 13 101 13 [1,6,12,4,0,5,10,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step314033 : Forces 13 101 13 [1,6,0,4,12,5,10,3,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step314034 : Forces 13 101 13 [1,6,0,4,0,5,10,3,12,8,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step220733 : Forces 13 101 12 [1,6,0,4,0,5,10,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step314031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314032⟩, True.intro⟩, step314033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142647 : Forces 13 101 11 [1,6,0,4,0,5,10,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step220733
  decide +kernel

theorem step142648 : Forces 13 101 11 [1,6,0,4,0,5,0,3,10,8,9,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step81834 : Forces 13 101 10 [1,6,0,4,0,5,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step142644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142645⟩, True.intro⟩, step142646⟩, True.intro⟩, step142647⟩, True.intro⟩, step142648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39164 : Forces 13 101 9 [1,6,0,4,0,5,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81830⟩, True.intro⟩, step81831⟩, True.intro⟩, step81832⟩, True.intro⟩, step81833⟩, True.intro⟩, step81834⟩, True.intro⟩
  decide +kernel

theorem step81835 : Forces 13 101 10 [1,6,0,4,0,5,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81836 : Forces 13 101 10 [1,6,9,4,0,5,0,3,0,0,8,2] [] Required := by
  refine priced 9999 [(175,p 0x1964c4a0a92731120a40c51862883142),(527,p 0x65529282649cc3462902946),(702,p 0x32a94941120e61a3148),(526,p 0x32a92941120e61a3148),(526,p 0x4a52)] ?_
  decide +kernel

theorem step81837 : Forces 13 101 10 [1,6,0,4,9,5,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step220734 : Forces 13 101 12 [1,6,0,4,0,5,9,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step220735 : Forces 13 101 12 [1,6,11,4,0,5,9,3,0,0,8,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step220736 : Forces 13 101 12 [1,6,0,4,11,5,9,3,0,0,8,2] [] Required := by
  refine priced 9999 [(278,p 0xcb2625031271493094944a4844818840c2),(555,p 0x32c98940949c4a4c2c518828c2),(1389,p 0x5294)] ?_
  decide +kernel

theorem step220737 : Forces 13 101 12 [1,6,0,4,0,5,9,3,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step384590 : Forces 13 101 14 [1,6,0,4,0,5,9,3,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384591 : Forces 13 101 14 [1,6,13,4,0,5,9,3,0,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step384592 : Forces 13 101 14 [1,6,0,4,13,5,9,3,0,11,8,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step384593 : Forces 13 101 14 [1,6,0,4,0,5,9,3,13,11,8,2] [] Required := by
  refine priced 9999 [(769,p 0x2241482c518828c2),(513,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step314035 : Forces 13 101 13 [1,6,0,4,0,5,9,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step384590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384591⟩, True.intro⟩, step384592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220738 : Forces 13 101 12 [1,6,0,4,0,5,9,3,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step314035
  decide +kernel

theorem step142649 : Forces 13 101 11 [1,6,0,4,0,5,9,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step220734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220735⟩, True.intro⟩, step220736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220737⟩, step220738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81838 : Forces 13 101 10 [1,6,0,4,0,5,9,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142649
  decide +kernel

theorem step220739 : Forces 13 101 12 [1,6,0,4,0,5,0,3,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220740 : Forces 13 101 12 [1,6,11,4,0,5,0,3,9,0,8,2] [] Required := by
  refine priced 25 [(1,p 0xc98a48c520a9273111ca40c51862883142),(3,p 0x19294914a41320e61a3148)] ?_
  decide +kernel

theorem step220741 : Forces 13 101 12 [1,6,0,4,11,5,0,3,9,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839441c834518828c2),(1,p 0xc98a48c520992730839439c834518828c2)] ?_
  decide +kernel

theorem step220742 : Forces 13 101 12 [1,6,0,4,0,5,11,3,9,0,8,2] [] Required := by
  refine priced 10006 [(273,p 0xc98a48c520628e294626494834618830c2),(182,p 0xc98a48c520628e294626414834518828c2),(818,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step220743 : Forces 13 101 12 [1,6,0,4,0,5,0,3,9,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142650 : Forces 13 101 11 [1,6,0,4,0,5,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step220739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220740⟩, True.intro⟩, step220741⟩, True.intro⟩, step220742⟩, True.intro⟩, True.intro⟩, step220743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81839 : Forces 13 101 10 [1,6,0,4,0,5,0,3,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142650
  decide +kernel

theorem step220744 : Forces 13 101 12 [1,6,0,4,0,5,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220745 : Forces 13 101 12 [1,6,11,4,0,5,0,3,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step220746 : Forces 13 101 12 [1,6,0,4,11,5,0,3,0,9,8,2] [] Required := by
  refine priced 10006 [(313,p 0x64c4a0a92730839441c834618830c2),(312,p 0x64c4a0a92730839441c834518828c2),(313,p 0x64c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step220747 : Forces 13 101 12 [1,6,0,4,0,5,11,3,0,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step220748 : Forces 13 101 12 [1,6,0,4,0,5,0,3,11,9,8,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step142651 : Forces 13 101 11 [1,6,0,4,0,5,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step220744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220745⟩, True.intro⟩, step220746⟩, True.intro⟩, step220747⟩, True.intro⟩, step220748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81840 : Forces 13 101 10 [1,6,0,4,0,5,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step142651
  decide +kernel

theorem step39165 : Forces 13 101 9 [1,6,0,4,0,5,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81836⟩, True.intro⟩, step81837⟩, True.intro⟩, step81838⟩, True.intro⟩, step81839⟩, step81840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17580 : Forces 13 101 8 [1,6,0,4,0,5,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39160⟩, True.intro⟩, step39161⟩, True.intro⟩, step39162⟩, True.intro⟩, step39163⟩, step39164⟩, step39165⟩, True.intro⟩
  decide +kernel

theorem step8139 : Forces 13 101 7 [1,6,0,4,0,5,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17580
  decide +kernel

theorem step8140 : Forces 13 101 7 [1,0,6,4,0,5,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step8141 : Forces 13 101 7 [1,0,0,4,6,5,0,3,0,0,0,2] [] Required := by
  refine priced 5000 [(17,p 0xcb2c98941930e614728a39089e3882),(394,p 0xcb2c98941524e610728839069a3082),(257,p 0x3262941ce70a1082)] ?_
  decide +kernel

theorem step8142 : Forces 13 101 7 [1,0,0,4,0,5,6,3,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step8143 : Forces 13 101 7 [1,0,0,4,0,5,0,3,6,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4c829069a3082),(571,p 0xcb2629231482649cc3c72906922082),(286,p 0xcb25a9229482649cc3462904922082),(857,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17581 : Forces 13 101 8 [1,0,0,4,0,5,0,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step81841 : Forces 13 101 10 [1,7,0,4,0,5,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81842 : Forces 13 101 10 [1,7,9,4,0,5,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step81843 : Forces 13 101 10 [1,7,0,4,9,5,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81844 : Forces 13 101 10 [1,7,0,4,0,5,9,3,0,6,0,2] [] Required := by
  refine priced 10000 [(625,p 0x3262d464c4a0524e292622414834518828c2),(312,p 0x19316a2a525025271a314824418820c2),(313,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step81845 : Forces 13 101 10 [1,7,0,4,0,5,0,3,9,6,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142652 : Forces 13 101 11 [1,7,0,4,0,5,0,3,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142653 : Forces 13 101 11 [1,7,10,4,0,5,0,3,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step142654 : Forces 13 101 11 [1,7,0,4,10,5,0,3,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step142655 : Forces 13 101 11 [1,7,0,4,0,5,10,3,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step142656 : Forces 13 101 11 [1,7,0,4,0,5,0,3,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81846 : Forces 13 101 10 [1,7,0,4,0,5,0,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step142652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142653⟩, True.intro⟩, step142654⟩, True.intro⟩, step142655⟩, True.intro⟩, step142656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39166 : Forces 13 101 9 [1,7,0,4,0,5,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81842⟩, True.intro⟩, step81843⟩, True.intro⟩, step81844⟩, True.intro⟩, step81845⟩, True.intro⟩, step81846⟩, True.intro⟩
  decide +kernel

theorem step17582 : Forces 13 101 8 [1,7,0,4,0,5,0,3,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step39166
  decide +kernel

theorem step17583 : Forces 13 101 8 [1,0,7,4,0,5,0,3,0,6,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step17584 : Forces 13 101 8 [1,0,0,4,7,5,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step17585 : Forces 13 101 8 [1,0,0,4,0,5,7,3,0,6,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17586 : Forces 13 101 8 [1,0,0,4,0,5,0,3,7,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step39167 : Forces 13 101 9 [1,0,0,4,0,5,0,3,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step39168 : Forces 13 101 9 [1,8,0,4,0,5,0,3,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39169 : Forces 13 101 9 [1,0,8,4,0,5,0,3,0,6,7,2] [] Required := by
  refine priced 40 [(2,p 0xc98941524e622394818a3122082),(4,p 0xa94941120e61a314814a3122082),(1,p 0x1325282241cc18a50e1882)] ?_
  decide +kernel

theorem step39170 : Forces 13 101 9 [1,0,0,4,8,5,0,3,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step39171 : Forces 13 101 9 [1,0,0,4,0,5,8,3,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step39172 : Forces 13 101 9 [1,0,0,4,0,5,0,3,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step17587 : Forces 13 101 8 [1,0,0,4,0,5,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step39167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39168⟩, step39169⟩, True.intro⟩, step39170⟩, True.intro⟩, step39171⟩, True.intro⟩, step39172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8144 : Forces 13 101 7 [1,0,0,4,0,5,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step17581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17582⟩, step17583⟩, True.intro⟩, step17584⟩, True.intro⟩, step17585⟩, True.intro⟩, step17586⟩, True.intro⟩, step17587⟩, True.intro⟩
  decide +kernel

theorem step17588 : Forces 13 101 8 [1,0,0,4,0,5,0,3,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step17589 : Forces 13 101 8 [1,7,0,4,0,5,0,3,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17590 : Forces 13 101 8 [1,0,7,4,0,5,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(85,p 0x32c98941728e622414820a31a3082),(593,p 0x32c98941324e622314818a3122082),(254,p 0x32a94941320e61a314814a3122082),(43,p 0x32a94941120e61a314814a3122082),(254,p 0x32a92941120e61a314814a3122082),(381,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step17591 : Forces 13 101 8 [1,0,0,4,7,5,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(112,p 0x32c98941924e61272883906962882),(113,p 0x32c98941920e61072883906962882),(674,p 0x32c98941320e61072883906962882),(112,p 0x1964c4a099073083945962882),(225,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step17592 : Forces 13 101 8 [1,0,0,4,0,5,7,3,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x32c98940c49c624c4c829089a3082),(652,p 0x195494a04a4e3462904922082),(870,p 0x294a0a1082)] ?_
  decide +kernel

theorem step17593 : Forces 13 101 8 [1,0,0,4,0,5,0,3,7,0,6,2] [] Required := by
  refine priced 10001 [(223,p 0x32629231482e51cc4c929079a3082),(179,p 0x32629231482a49cc4c829069a3082),(669,p 0x3262922d482649cc3462905922082),(45,p 0x1929492649cc3462904922082),(848,p 0xa1082)] ?_
  decide +kernel

theorem step81847 : Forces 13 101 10 [1,0,0,4,0,5,0,3,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step220749 : Forces 13 101 12 [1,9,0,4,0,5,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220750 : Forces 13 101 12 [1,9,11,4,0,5,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step220751 : Forces 13 101 12 [1,9,0,4,11,5,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step314036 : Forces 13 101 13 [1,9,0,4,0,5,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314037 : Forces 13 101 13 [1,9,12,4,0,5,11,3,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step314038 : Forces 13 101 13 [1,9,0,4,12,5,11,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step314039 : Forces 13 101 13 [1,9,0,4,0,5,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220752 : Forces 13 101 12 [1,9,0,4,0,5,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step314036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314037⟩, True.intro⟩, step314038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220753 : Forces 13 101 12 [1,9,0,4,0,5,0,3,11,7,6,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step142657 : Forces 13 101 11 [1,9,0,4,0,5,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step220749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220750⟩, True.intro⟩, step220751⟩, True.intro⟩, step220752⟩, True.intro⟩, step220753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81848 : Forces 13 101 10 [1,9,0,4,0,5,0,3,0,7,6,2] [] Required := by
  refine advance 0 2 ?_ step142657
  decide +kernel

theorem step81849 : Forces 13 101 10 [1,0,9,4,0,5,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step81850 : Forces 13 101 10 [1,0,0,4,9,5,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step81851 : Forces 13 101 10 [1,0,0,4,0,5,9,3,0,7,6,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c4a4c4482906962882),(1333,p 0x12948529448a1082),(667,p 0x529438a1082)] ?_
  decide +kernel

theorem step81852 : Forces 13 101 10 [1,0,0,4,0,5,0,3,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39173 : Forces 13 101 9 [1,0,0,4,0,5,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step81847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81848⟩, step81849⟩, True.intro⟩, step81850⟩, True.intro⟩, step81851⟩, True.intro⟩, step81852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17594 : Forces 13 101 8 [1,0,0,4,0,5,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step39173
  decide +kernel

theorem step8145 : Forces 13 101 7 [1,0,0,4,0,5,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step17588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17589⟩, step17590⟩, True.intro⟩, step17591⟩, True.intro⟩, step17592⟩, True.intro⟩, step17593⟩, step17594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3139 : Forces 13 101 6 [1,0,0,4,0,5,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8139⟩, step8140⟩, True.intro⟩, step8141⟩, True.intro⟩, step8142⟩, True.intro⟩, step8143⟩, step8144⟩, step8145⟩, True.intro⟩
  decide +kernel

theorem step8146 : Forces 13 101 7 [1,0,0,4,0,0,5,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931281293934472905962882),(1,p 0x1965925281293913c62904922082),(1,p 0xcb2992940f34529038e1882)] ?_
  decide +kernel

theorem step81853 : Forces 13 101 10 [1,6,0,4,0,0,5,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step81854 : Forces 13 101 10 [1,6,9,4,0,0,5,3,0,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x65954a4a0524e4511ca40a51852882942),(1429,p 0xcb2a92940949c8962948)] ?_
  decide +kernel

theorem step81855 : Forces 13 101 10 [1,6,0,4,9,0,5,3,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x65964c4a05a4e4c8314418834518828c2),(527,p 0x6595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step81856 : Forces 13 101 10 [1,6,0,4,0,9,5,3,0,0,0,2] [] Required := by
  refine priced 10005 [(60,p 0x65964c4a0624e312626494844818840c2),(297,p 0x65964c4a0624e312626494844718838c2),(60,p 0x65964c4a0624e292626414844718838c2),(535,p 0x32caa525025271a294824418820c2),(1191,p 0x325294)] ?_
  decide +kernel

theorem step81857 : Forces 13 101 10 [1,6,0,4,0,0,5,3,9,0,0,2] [] Required := by
  refine priced 9999 [(556,p 0x659314918a40c51caa2414834518828c2),(277,p 0x659314916a40a51c9a239482c518828c2),(278,p 0x64a528896294824418820c2)] ?_
  decide +kernel

theorem step81858 : Forces 13 101 10 [1,6,0,4,0,0,5,3,0,9,0,2] [] Required := by
  refine priced 80 [(1,p 0x64c5a8c98940c49caa241483c518828c2),(5,p 0x64c5a8c96940a49c9a241482c518828c2),(4,p 0x64c5a8a92940949c89a294824418820c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step142658 : Forces 13 101 11 [1,6,0,4,0,0,5,3,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step142659 : Forces 13 101 11 [1,6,10,4,0,0,5,3,0,0,9,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step142660 : Forces 13 101 11 [1,6,0,4,10,0,5,3,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a05a4e4c831441883c518828c2),(834,p 0xa52818c6)] ?_
  decide +kernel

theorem step142661 : Forces 13 101 11 [1,6,0,4,0,10,5,3,0,0,9,2] [] Required := by
  refine priced 9997 [(238,p 0x1964c4a0624e292622414834518828c2),(476,p 0x1964c4a0524e252622414834518828c2),(476,p 0xca64a5025271a294824418820c2),(715,p 0x5294)] ?_
  decide +kernel

theorem step142662 : Forces 13 101 11 [1,6,0,4,0,0,5,3,10,0,9,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a40c51caa641483c518828c2),(384,p 0x19314918a40c51c9a239482c518828c2),(385,p 0xa528896294824418820c2)] ?_
  decide +kernel

theorem step314040 : Forces 13 101 13 [1,6,0,4,0,0,5,3,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step314041 : Forces 13 101 13 [1,6,12,4,0,0,5,3,0,10,9,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step314042 : Forces 13 101 13 [1,6,0,4,12,0,5,3,0,10,9,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a05a4e4c8314418834518828c2),(1,p 0x64a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step384594 : Forces 13 101 14 [1,6,0,4,0,12,5,3,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384595 : Forces 13 101 14 [1,6,13,4,0,12,5,3,0,10,9,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step384596 : Forces 13 101 14 [1,6,0,4,13,12,5,3,0,10,9,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step384597 : Forces 13 101 14 [1,6,0,4,0,12,5,3,13,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step314043 : Forces 13 101 13 [1,6,0,4,0,12,5,3,0,10,9,2] [] Required := by
  refine splitGap ?_ step384594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384595⟩, True.intro⟩, step384596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314044 : Forces 13 101 13 [1,6,0,4,0,0,5,3,12,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step220754 : Forces 13 101 12 [1,6,0,4,0,0,5,3,0,10,9,2] [] Required := by
  refine splitGap ?_ step314040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314041⟩, True.intro⟩, step314042⟩, step314043⟩, True.intro⟩, True.intro⟩, step314044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142663 : Forces 13 101 11 [1,6,0,4,0,0,5,3,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step220754
  decide +kernel

theorem step81859 : Forces 13 101 10 [1,6,0,4,0,0,5,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step142658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142659⟩, True.intro⟩, step142660⟩, step142661⟩, True.intro⟩, True.intro⟩, step142662⟩, step142663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39174 : Forces 13 101 9 [1,6,0,4,0,0,5,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81854⟩, True.intro⟩, step81855⟩, step81856⟩, True.intro⟩, True.intro⟩, step81857⟩, step81858⟩, step81859⟩, True.intro⟩
  decide +kernel

theorem step17595 : Forces 13 101 8 [1,6,0,4,0,0,5,3,0,0,0,2] [] Required := by
  refine advance 6 8 ?_ step39174
  decide +kernel

theorem step8147 : Forces 13 101 7 [1,6,0,4,0,0,5,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17595
  decide +kernel

theorem step8148 : Forces 13 101 7 [1,0,6,4,0,0,5,3,0,0,0,2] [] Required := by
  refine priced 10003 [(179,p 0xcb2c98940c49caa241481ca3162882),(446,p 0xcb2c94940a49c89e314814a3122082),(536,p 0xcb2a92940949c89e314814a3122082),(446,p 0xcb2a92940949c89a294814a3122082),(179,p 0x325294)] ?_
  decide +kernel

theorem step8149 : Forces 13 101 7 [1,0,0,4,6,0,5,3,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2c96940a49c89062883105962882)] ?_
  decide +kernel

theorem step8150 : Forces 13 101 7 [1,0,0,4,0,6,5,3,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step8151 : Forces 13 101 7 [1,0,0,4,0,0,5,3,6,0,0,2] [] Required := by
  refine priced 9999 [(223,p 0xcb26292314818a3994c929089e3882),(525,p 0xcb26292314818a3934472905962882),(39,p 0x32b94a4932c52904922082),(66,p 0x32b94a48f2c52904922082),(39,p 0xc94a50f2c52904922082),(840,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8152 : Forces 13 101 7 [1,0,0,4,0,0,5,3,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0xc98b51931281893934482906962882),(715,p 0x19316a1294912c529048e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step8153 : Forces 13 101 7 [1,0,0,4,0,0,5,3,0,0,6,2] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step3140 : Forces 13 101 6 [1,0,0,4,0,0,5,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8147⟩, step8148⟩, True.intro⟩, step8149⟩, step8150⟩, True.intro⟩, True.intro⟩, step8151⟩, step8152⟩, step8153⟩, True.intro⟩
  decide +kernel

theorem step3141 : Forces 13 101 6 [1,0,0,4,0,0,0,3,5,0,0,2] [] Required := by
  refine priced 5001 [(22,p 0x1964c52462906554c82906962882),(403,p 0x1964c52462905534472906962882),(15,p 0x1964c52462904d33462904922082),(110,p 0x1964a52452904d12c52904922082),(264,p 0x62d618c60a1082)] ?_
  decide +kernel

end Pure13L101
