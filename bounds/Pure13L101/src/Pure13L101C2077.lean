import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3539 : Forces 13 101 6 [0,1,0,0,0,0,0,4,0,3,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a689e58a310b),(1,p 0x3262d46494a09a279a4883109),(1,p 0x3262d44c94a089e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step20897 : Forces 13 101 8 [5,1,0,0,0,0,0,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20898 : Forces 13 101 8 [5,1,7,0,0,0,0,4,0,3,0,2] [] Required := by
  refine priced 80 [(1,p 0xc98b51931282a9a268c41862082902),(1,p 0xc98b51931282a8a268a41852082902),(11,p 0xc98b51529282289a58841842082102),(5,p 0xc98b51525282269a2108),(9,p 0x79a294a),(8,p 0x294a)] ?_
  decide +kernel

theorem step20899 : Forces 13 101 8 [5,1,0,7,0,0,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(31,p 0xc98b519312832aa2414834618828c2),(23,p 0xc98b519312832aa241482c518828c2),(31,p 0xc98b51931282a9a241482c518828c2),(489,p 0xc98b51931282a8a239482c518828c2),(54,p 0xc98b51931282a8a239482c518820c2),(868,p 0xc98b51529282289a314824418818c2),(155,p 0x64c5a889a294a),(39,p 0x19316a22318c),(155,p 0x19316a1e318c)] ?_
  decide +kernel

theorem step20900 : Forces 13 101 8 [5,1,0,0,7,0,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(385,p 0xc98b51931282a990629134618828c2),(384,p 0xc98b51931282a890628d2c518828c2),(385,p 0xc98b51525282288c628b1c318818c2),(384,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step20901 : Forces 13 101 8 [5,1,0,0,0,7,0,4,0,3,0,2] [] Required := by
  refine priced 10001 [(385,p 0xc98b51931282a41cc44d2c518820c2),(192,p 0xc98b51931282641cc44d2c518820c2),(769,p 0xc98b51529282241cc3cd24418818c2),(192,p 0xc98b51529282241cc34d24418818c2),(193,p 0xc98b51525282241cc34b1c318818c2),(192,p 0x3262d41ce7162108)] ?_
  decide +kernel

theorem step20902 : Forces 13 101 8 [5,1,0,0,0,0,7,4,0,3,0,2] [] Required := by
  refine priced 10000 [(447,p 0xc98b519312818939545134618828c2),(325,p 0xc98b519292814939144d2c518820c2),(41,p 0x64c5a8a9494113cb24418820c2),(122,p 0x64c5a8a94941134b24418818c2),(163,p 0x64c5a8a92941134b1c318818c2),(569,p 0x64c5a869648e18c4)] ?_
  decide +kernel

theorem step20903 : Forces 13 101 8 [5,1,0,0,0,0,0,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step20904 : Forces 13 101 8 [5,1,0,0,0,0,0,4,0,3,7,2] [] Required := by
  refine priced 10002 [(556,p 0x32625055144d2c518820c2),(555,p 0x3252504513cd24418820c2),(556,p 0x525244f34b1c318818c2),(277,p 0x1e69648e18c4),(834,p 0x1e6962108)] ?_
  decide +kernel

theorem step9286 : Forces 13 101 7 [5,1,0,0,0,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step20897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20898⟩, step20899⟩, step20900⟩, step20901⟩, step20902⟩, True.intro⟩, step20903⟩, True.intro⟩, step20904⟩, True.intro⟩
  decide +kernel

theorem step3540 : Forces 13 101 6 [5,1,0,0,0,0,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step9286
  decide +kernel

theorem step3541 : Forces 13 101 6 [0,1,5,0,0,0,0,4,0,3,0,2] [] Required := by
  refine priced 10003 [(50,p 0x19316a3262505d544f1c830c410d),(273,p 0x19316a32625055544f1c830c410d),(50,p 0x19316a32625055344d18830a410b),(249,p 0x19316a32625055344d1883084109),(50,p 0x19316a3262505513cb1483084109),(149,p 0xc98b51525282279e58a4187),(149,p 0x3262d429292279e58a4187),(149,p 0x3262d429292279a5884187),(100,p 0x3262d429292279a4884187),(348,p 0x3262d42929226964884187),(100,p 0xc98b50a4a489a5884207),(49,p 0xc98b5094a489a5884207),(100,p 0x3262d425291e68a5287),(3184,p 0x3)] ?_
  decide +kernel

theorem step3542 : Forces 13 101 6 [0,1,0,5,0,0,0,4,0,3,0,2] [] Required := by
  refine priced 10001 [(268,p 0x19316a32625065544829068a310b),(17,p 0x19316a3262504d344729068a310b),(453,p 0x19316a3262504d344729058a310b),(17,p 0x19316a3262504513c629058a310b),(470,p 0x19316a2a4a504513462904883109),(25,p 0x3262d444d2c52904883105),(59,p 0x19316a0c6305),(4178,p 0x3)] ?_
  decide +kernel

theorem step3543 : Forces 13 101 6 [0,1,0,0,5,0,0,4,0,3,0,2] [] Required := by
  refine priced 10002 [(75,p 0x19316a32625055320c51e68a310b),(298,p 0x19316a32625055320c51e58a310b),(75,p 0x19316a3262504d320c51e58a310b),(74,p 0x19316a3262504d120c51e58a310b),(299,p 0x19316a3262504d120c51a58a310b),(75,p 0x19316a32525045120c51a58a3107),(149,p 0x19316a2a4a5044f1cc51a3863107),(373,p 0x64c5a8525244f1cc5163863107),(149,p 0x64c5a84a523cf18c5163863107),(75,p 0x19316a0e7385),(3358,p 0x3)] ?_
  decide +kernel

theorem step3544 : Forces 13 101 6 [0,1,0,0,0,5,0,4,0,3,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625054a3988a268c310d),(714,p 0x19316a2e525044839869a4883107),(715,p 0x19316a2a4a504483986963863107),(357,p 0x18b585)] ?_
  decide +kernel

theorem step3545 : Forces 13 101 6 [0,1,0,0,0,0,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(588,p 0x19316a32625029272289e58a3109),(588,p 0xc98b51729282279a4883109),(589,p 0x3262d429291e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step3546 : Forces 13 101 6 [0,1,0,0,0,0,0,4,5,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a689e58a310b),(1,p 0xc98b50c5a49a279a4883109),(1,p 0x64c5a889e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3547 : Forces 13 101 6 [0,1,0,0,0,0,0,4,0,3,5,2] [] Required := by
  refine priced 10000 [(588,p 0x64c4a0aa289e58a3109),(588,p 0x5ca4a08a279a4883109),(589,p 0xa4a489e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step1129 : Forces 13 101 5 [0,1,0,0,0,0,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step3539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3540⟩, True.intro⟩, step3541⟩, step3542⟩, step3543⟩, step3544⟩, step3545⟩, True.intro⟩, step3546⟩, True.intro⟩, step3547⟩, True.intro⟩
  decide +kernel

theorem step1130 : Forces 13 101 5 [0,1,0,0,0,0,0,0,4,3,0,2] [] Required := by
  refine priced 10001 [(435,p 0x3262d4316932aa699e68c310b),(217,p 0x3262d431692a9a679a58a3109),(218,p 0x3262d431692a9a679a4883109),(434,p 0x3262d431692699e7964883107),(1305,p 0x16b585),(2174,p 0x3)] ?_
  decide +kernel

theorem step1131 : Forces 13 101 5 [0,1,0,0,0,0,0,0,0,3,4,2] [] Required := by
  refine priced 9999 [(190,p 0xcb2cae89e68c310b),(286,p 0xca69a279a4883109),(667,p 0xca689e6964883107),(286,p 0x9a689e6963863107),(666,p 0x9a289e6963863107),(572,p 0x9a279a5884205),(285,p 0x1321081a5884205),(96,p 0x21081a5884205),(476,p 0x84205884205),(95,p 0x108405)] ?_
  decide +kernel

theorem step1132 : Forces 13 101 5 [0,1,0,0,0,0,0,0,0,0,3,2] [4] Required := by
  refine priced 18 [(1,p 0x32cb29a689e58a310b),(1,p 0x32ca69a279a4883109),(1,p 0x329a689e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step1133 : Forces 13 101 5 [4,1,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine collision 0 2 10 12 5 ?_
  decide +kernel

theorem step1134 : Forces 13 101 5 [0,1,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 10 12 5 ?_
  decide +kernel

end Pure13L101
